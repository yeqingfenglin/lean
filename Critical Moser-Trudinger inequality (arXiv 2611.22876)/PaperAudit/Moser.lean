import MoserLevels
import MoserInterval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The one-dimensional Moser lemma

Lemma 6.2 of arXiv:2611.22876v2, including the quadratic exponent for n = 1.
The integrability conjunct on the derivative is part of the finite energy
condition. The conclusion uses a nonnegative integral, so it entails finiteness.
-/

set_option autoImplicit false
open CriticalMT MeasureTheory Set Filter
open scoped ENNReal

namespace PaperAudit

theorem moser_lemma (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ → ℝ,
      (∀ a b : ℝ, a ≤ b → b ≤ 0 → AbsolutelyContinuousOnInterval w a b) →
      MonotoneOn w (Iic 0) → w 0 = 0 →
      IntegrableOn (fun t => |deriv w t| ^ (n+1)) (Iic 0) →
      (∫ t in Iic (0:ℝ), |deriv w t| ^ (n+1)) ≤ 1 →
      (∫⁻ t in Iic (0:ℝ), ENNReal.ofReal
        (Real.exp ((-w t)^(((n:ℝ)+1)/n)) * Real.exp t)) ≤ ENNReal.ofReal C := by
  refine ⟨criticalConstant n,endpointConstant_pos _,?_⟩
  intro w hc hm h0 hi he
  let ν : Measure ℝ := volume.restrict (Iic 0)
  let ρ := fun t => ENNReal.ofReal (Real.exp t)
  let μ := ν.withDensity ρ
  have hρ : Measurable ρ := Real.continuous_exp.measurable.ennreal_ofReal
  have int (b : ℝ) : (∫⁻ t in Iic b, ρ t) = ENNReal.ofReal (Real.exp b) := by
    rw [← integral_exp_Iic b]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic b)
      (Eventually.of_forall fun x => (Real.exp_pos x).le)).symm
  have hmass : μ univ = 1 := by
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    change (∫⁻ t in Iic (0:ℝ), ρ t) = 1
    rw [int,Real.exp_zero,ENNReal.ofReal_one]
  let _ : IsFiniteMeasure μ := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hb (b : ℝ) : (μ (Iic b)).toReal ≤ Real.exp b := by
    have ht : μ (Iic b) ≤ ENNReal.ofReal (Real.exp b) := by
      unfold μ ν
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        ← int]
      exact lintegral_mono_set inter_subset_left
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans
      (ENNReal.toReal_ofReal (Real.exp_pos _).le).le
  have levels := moser_levels hn hc hm h0 hi he (fun a b r hab hb0 hr =>
    moser_interval hn hab (hc a b hab hb0)
      (hi.mono_set (fun _ hx => hx.2.trans hb0)) hr) μ hb
  let q := ((n:ℝ)+1)/n
  let X := fun x => ENNReal.ofReal ((-w x)^q)
  have cover : ∀ᵐ x ∂μ, ∀ k : ℕ, (k : ℝ≥0∞) ≤ X x →
      x ∈ {y | y ≤ 0 ∧ levelRoot n k ≤ -w y} := by
    have ha : ∀ᵐ x ∂μ, x ∈ Iic (0:ℝ) :=
      (withDensity_absolutelyContinuous ν ρ).ae_le (ae_restrict_mem measurableSet_Iic)
    filter_upwards [ha] with x hx
    intro k hk
    have hneg : 0 ≤ -w x := neg_nonneg.mpr
      ((hm hx (mem_Iic.mpr (le_refl (0:ℝ))) (mem_Iic.mp hx)).trans_eq h0)
    refine ⟨hx,?_⟩
    have hk' := ENNReal.toReal_mono (show X x ≠ ⊤ from ENNReal.ofReal_ne_top) hk
    unfold X at hk'
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.rpow_nonneg hneg q)] at hk'
    by_contra! h
    have hlt := Real.rpow_lt_rpow hneg h (show 0 < q by unfold q; positivity)
    rw [show levelRoot n k ^ q = _ from levelRoot_rpow hn k] at hlt
    exact hlt.not_ge hk'
  have hbound := endpoint_of_twoLevels hn (le_refl (0:ℝ)) μ hmass.le X _ cover levels
  rw [Real.exp_zero,mul_one] at hbound
  unfold μ at hbound
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable ν hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hbound
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hbound
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iic (a:=(0:ℝ)))] with x hx
  have hneg : 0 ≤ -w x := neg_nonneg.mpr
    ((hm hx (mem_Iic.mpr (le_refl (0:ℝ))) (mem_Iic.mp hx)).trans_eq h0)
  have hc' : (X x : EReal) = ((-w x)^q : ℝ) := by
    unfold X
    rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.rpow_nonneg hneg q)]
  change ENNReal.ofReal (Real.exp ((-w x)^q) * Real.exp x) =
    ENNReal.ofReal (Real.exp x) * EReal.exp (X x : EReal)
  rw [hc',EReal.exp_coe,mul_comm (Real.exp _),ENNReal.ofReal_mul (Real.exp_pos x).le]

end PaperAudit

#print axioms PaperAudit.moser_lemma
