import CheegerColding.WeightedTranslation
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging translations over a ball of the target space
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open scoped ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {o : X} {r C A : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : X → E} {W : X → ℝ}
  [ProperSpace X] [IsFiniteMeasureOnCompacts μ] {ψ : E → ℝ} {ρ : ℝ}
  [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {ν : Measure E}
  [Measure.IsAddHaarMeasure ν] {Ω : Set E}

omit [NormedSpace ℝ E] in
private theorem integral_shift_ball (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (hψ : Continuous ψ) (hq : ∀ z, ψ z ∈ Icc 0 1) (hΩ : MeasurableSet Ω)
    (hs : Function.support ψ ⊆ Ω) (hf : ν Ω ≠ ⊤) (a : E) (ρ : ℝ) :
    (∫ w in ball 0 ρ, ψ (a + w) ∂ν) ≤ ν.real Ω := by
  let S := (fun w => a + w) ⁻¹' Ω
  have hS : MeasurableSet S := hΩ.preimage (continuous_const.add continuous_id).measurable
  have he : ν S = ν Ω := measure_preimage_add ν a Ω
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (he.trans_ne hf))
  have hh : ∀ w, ψ (a+w) ≤ S.indicator (fun _ => (1 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      exact (hq _).2
    rw [indicator_of_notMem hw]
    exact le_of_eq (Classical.byContradiction fun hn => hw (hs hn))
  apply (setIntegral_mono_ae (integrable_ball_of_continuous
    (hψ.comp (continuous_const.add continuous_id)) _ _) hi.integrableOn
    (Eventually.of_forall hh)).trans
  apply (setIntegral_le_integral hi (Eventually.of_forall fun _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _)).trans
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,he,measureReal_def]

theorem WeightedVariation.average (h : WeightedVariation μ o r U W C A)
    (hψ : ContDiff ℝ ∞ ψ) (hq : ∀ z, ψ z ∈ Icc 0 1) (hΩ : MeasurableSet Ω)
    (hs : Function.support ψ ⊆ Ω) (hf : ν Ω ≠ ⊤) (hρ : 0 < ρ) :
    MeanBound μ (ball o r) (fun x => W x * ψ (U x))
      (C * ν.real Ω / ν.real (ball 0 ρ) + A * ρ) := by
  let B := ball o r
  let T := ball (0:E) ρ
  let F (w : E) (x : X) := W x * ψ (U x + w)
  have hF : Continuous (Function.uncurry F) := (h.weight.comp continuous_snd).mul
    (hψ.continuous.comp ((h.map.comp continuous_snd).add continuous_fst))
  have hi : Integrable (Function.uncurry F) ((ν.restrict T).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact ((isCompact_closedBall 0 ρ).prod
      (isCompact_closedBall o r))).mono_set (prod_mono ball_subset_closedBall ball_subset_closedBall)
  let a := ∫ x in B, W x * ψ (U x) ∂μ
  let b := (A * μ.real B) * ρ
  have hl : (∫ _ in T, a - b ∂ν) ≤ ∫ w in T, ∫ x in B, F w x ∂μ ∂ν := by
    apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      hi.integral_prod_left measurableSet_ball
    exact fun _ hw => sub_le_iff_le_add.mpr (h.translate hψ hq hρ hw)
  have hu : (∫ x in B, ∫ w in T, F w x ∂ν ∂μ) ≤ ∫ _ in B, C * ν.real Ω ∂μ := by
    apply setIntegral_mono_on hi.integral_prod_right
      (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
    intro x hx
    change (∫ w in T, W x * ψ (U x + w) ∂ν) ≤ _
    rw [integral_const_mul]
    have ht := integral_shift_ball ν hψ.continuous hq hΩ hs hf (U x) ρ
    exact (mul_le_mul_of_nonneg_left ht (h.range x hx).1).trans
      (mul_le_mul_of_nonneg_right (h.range x hx).2 measureReal_nonneg)
  rw [integral_integral_swap (f := F) hi] at hl
  have he := hl.trans hu
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at he
  have hp : 0 < ν.real T := ENNReal.toReal_pos (measure_ball_pos ν _ hρ).ne' measure_ball_lt_top.ne
  refine ⟨integrable_ball_of_continuous (h.weight.mul (hψ.continuous.comp h.map)) _ _,?_⟩
  have hd := (le_div_iff₀' hp).mpr he
  change a ≤ (C * ν.real Ω / ν.real T + A * ρ) * μ.real B
  exact (sub_le_iff_le_add.mp hd).trans_eq (by unfold b; ring)

end CheegerColding