import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distribution estimates for Section 2 of arXiv:2603.25511v2

The proof first bounds the nonnegative Lebesgue integral. This yields
integrability as well as the numerical bound for the real integral.
-/

noncomputable section
namespace HessianEstimates

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : X → ℝ} {C q p α l d : ℝ}

/-- Integrate a power tail at levels above one. -/
theorem integral_of_power_tail (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hC : 0 ≤ C) (hq : 1 < q)
    (htail : ∀ t : ℝ, 1 < t → μ.real {x | t < f x} ≤ C * t ^ (-q)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real univ + C / (q - 1) := by
  have h0 : 0 ≤ᵐ[μ] f := ae_of_all μ hn
  have hq' : -q < -1 := neg_lt_neg hq
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (-q)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hq' zero_lt_one).const_mul C
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ => C * t ^ (-q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _)
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (μ.real univ + C / (q - 1)) := by
    rw [lintegral_eq_lintegral_meas_lt μ h0 hf.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      ENNReal.ofReal_add measureReal_nonneg (div_nonneg hC (sub_nonneg.mpr hq.le))]
    apply le_trans (lintegral_union_le _ _ _)
    apply add_le_add
    · calc
        _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, μ univ := lintegral_mono (fun _ => measure_mono (subset_univ _))
        _ = _ := by simp [Real.volume_Ioc, ofReal_measureReal]
    · calc
        _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ (-q)) := by
          apply setLIntegral_mono' measurableSet_Ioi
          intro t ht
          rw [← ofReal_measureReal (μ := μ) (s := {x | t < f x})]
          exact ENNReal.ofReal_le_ofReal (htail t ht)
        _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hi hp, integral_const_mul,
            integral_Ioi_rpow_of_lt hq' zero_lt_one, Real.one_rpow]
          congr 1
          rw [show -q + 1 = -(q - 1) by ring, neg_div_neg_eq, ← mul_div_assoc, mul_one]
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).mpr
    (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans
    (ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg
      (div_nonneg hC (sub_nonneg.mpr hq.le)))).le

/-- The strong estimate for each strictly smaller power, with explicit loss. -/
theorem moment_of_weak_bound (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hC : 0 ≤ C) (hp : 0 < p) (hpq : p < q)
    (htail : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ C * t ^ (-q)) :
    Integrable (fun x => f x ^ p) μ ∧
      (∫ x, f x ^ p ∂μ) ≤ μ.real univ + C * p / (q - p) := by
  have hq : 1 < q / p := (one_lt_div hp).mpr hpq
  rw [show C * p / (q - p) = C / (q / p - 1) by
    rw [div_sub_one hp.ne', div_div_eq_mul_div]]
  apply integral_of_power_tail (hf.pow_const p) (fun x => Real.rpow_nonneg (hn x) _) hC hq
  intro t ht
  have ht0 := zero_lt_one.trans ht
  have hs : {x | t < f x ^ p} ⊆ {x | t ^ p⁻¹ < f x} :=
    fun x hx => (Real.rpow_inv_lt_iff_of_pos ht0.le (hn x) hp).mpr hx
  refine (measureReal_mono hs).trans ((htail _ (Real.rpow_pos_of_pos ht0 p⁻¹)).trans ?_)
  rw [← Real.rpow_mul ht0.le, show p⁻¹ * -q = -(q / p) by ring]

/-- The critical Brezis–Merle integral follows by applying the same layer-cake
argument to the exponential. Here `C` includes the volume of the domain. -/
theorem exponential_of_tail (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hC : μ.real univ ≤ C) (hl : 0 < l) (hla : l < α) (hd : 0 < d)
    (htail : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ C * Real.exp (-α * t ^ d)) :
    Integrable (fun x => Real.exp (l * f x ^ d)) μ ∧
      (∫ x, Real.exp (l * f x ^ d) ∂μ) ≤ α * C / (α - l) := by
  have hq : 1 < α / l := (one_lt_div hl).mpr hla
  have ht : ∀ t : ℝ, 1 < t →
      μ.real {x | t < Real.exp (l * f x ^ d)} ≤ C * t ^ (-(α / l)) := by
    intro t ht
    have ht0 := zero_lt_one.trans ht
    have hs : 0 < Real.log t / l := div_pos (Real.log_pos ht) hl
    have hi : {x | t < Real.exp (l * f x ^ d)} ⊆ {x | (Real.log t / l) ^ d⁻¹ < f x} := by
      intro x hx
      apply (Real.rpow_inv_lt_iff_of_pos hs.le (hn x) hd).mpr
      rw [div_lt_iff₀ hl, mul_comm]
      exact (Real.log_lt_iff_lt_exp ht0).mpr hx
    apply (measureReal_mono hi).trans
    apply (htail _ (Real.rpow_pos_of_pos hs d⁻¹)).trans
    rw [Real.rpow_inv_rpow hs.le hd.ne', Real.rpow_def_of_pos ht0,
      show -α * (Real.log t / l) = Real.log t * -(α / l) by ring]
  obtain ⟨hi, hb⟩ := integral_of_power_tail ((measurable_const.mul (hf.pow_const d)).exp)
    (fun _ => (Real.exp_pos _).le) (measureReal_nonneg.trans hC) hq ht
  refine ⟨hi, hb.trans ((add_le_add_left hC _).trans ?_)⟩
  rw [div_sub_one hl.ne', div_div_eq_mul_div]
  have hd' : 0 < α - l := sub_pos.mpr hla
  exact le_of_eq (by field_simp; ring)

end HessianEstimates

