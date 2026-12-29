import CheegerColding.WeightedVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Small translations of test functions against a weighted push-forward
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

private theorem shifted_integral_deriv (hU : Continuous U) (hW : Continuous W)
    (hψ : ContDiff ℝ ∞ ψ) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in ball o r, W x * ψ (U x + s • v) ∂μ)
      (∫ x in ball o r, W x * fderiv ℝ ψ (U x + t • v) v ∂μ) t := by
  let F (s : ℝ) (x : X) := W x * ψ (U x + s • v)
  let G (s : ℝ) (x : X) := W x * fderiv ℝ ψ (U x + s • v) v
  have hc (s) : Continuous (F s) := hW.mul (hψ.continuous.comp (hU.add continuous_const))
  have hg : Continuous (Function.uncurry G) :=
    (hW.comp continuous_snd).mul (((hψ.continuous_fderiv (by simp)).comp
      ((hU.comp continuous_snd).add (continuous_fst.smul continuous_const))).clm_apply continuous_const)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall o r)).exists_bound_of_continuousOn hg.continuousOn
  have ht : Continuous (G t) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => B) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (integrable_ball_of_continuous (hc t) o r) ht.aestronglyMeasurable ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_).2
  · exact (ae_restrict_mem measurableSet_ball).mono fun x hx s hs =>
      hB (s,x) ⟨hs,ball_subset_closedBall hx⟩
  · refine Eventually.of_forall fun x s _ => ?_
    have hd : HasDerivAt (fun a : ℝ => U x + a • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add (U x)
    exact (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hd).const_mul (W x)

theorem WeightedVariation.translate (h : WeightedVariation μ o r U W C A)
    (hψ : ContDiff ℝ ∞ ψ) (hq : ∀ z, ψ z ∈ Icc 0 1)
    (hρ : 0 < ρ) {w : E} (hw : w ∈ ball 0 ρ) :
    (∫ x in ball o r, W x * ψ (U x) ∂μ) ≤
      (∫ x in ball o r, W x * ψ (U x + w) ∂μ) + (A * μ.real (ball o r)) * ρ := by
  let v := ρ⁻¹ • w
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),
      ← div_eq_inv_mul,div_le_iff₀ hρ,one_mul]
    exact (mem_ball_zero_iff.mp hw).le
  let f (t : ℝ) := ∫ x in ball o r, W x * ψ (U x + t • v) ∂μ
  let g (t : ℝ) := ∫ x in ball o r, W x * fderiv ℝ ψ (U x + t • v) v ∂μ
  have hd (t) : HasDerivAt f (g t) t := shifted_integral_deriv h.map h.weight hψ v t
  have hb (t : ℝ) : ‖g t‖ ≤ A * μ.real (ball o r) := by
    have ht : ContDiff ℝ ∞ (fun z => ψ (z + t • v)) := hψ.comp (contDiff_id.add contDiff_const)
    have hh := h.abs_bound ht (fun z => hq _) hv
    simp only [fderiv_comp_add_right] at hh
    rwa [Real.norm_eq_abs]
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ ρ) (mem_univ 0)
  rw [Real.norm_eq_abs,zero_sub,norm_neg,Real.norm_eq_abs,abs_of_pos hρ] at hh
  have hn := (le_abs_self _).trans hh
  simp only [f,v,zero_smul,add_zero,smul_inv_smul₀ hρ.ne'] at hn
  exact sub_le_iff_le_add'.mp hn

end CheegerColding