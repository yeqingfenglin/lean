import CriticalMT.Normalization

/-! # Supercritical parameters in the manuscript normalization -/

set_option autoImplicit false
open MeasureTheory Set KEBall
open scoped ENNReal

namespace CriticalMT

theorem sharp_parameter {n : ℕ} (hn : 0 < n) {A : ℝ} (ha : paperAlpha n < A) :
    ∃ a : ℝ, (n:ℝ) < a ∧ ∀ e : ℝ≥0∞, 0 < e → e ≤ 1 → ∀ x : ℝ,
      a * |x| ^ (((n:ℝ)+1)/n) ≤ A * |x / paperNorm n e| ^ (((n:ℝ)+1)/n) := by
  have hp : 0 < paperAlpha n := by unfold paperAlpha; positivity
  have hA := hp.trans ha
  let a := A * (((n:ℝ)+1)^(1/(n:ℝ))) / (2*Real.pi)
  have ha' : (n:ℝ) < a := by
    unfold a
    unfold paperAlpha at ha
    rw [div_lt_iff₀ (by positivity)] at ha
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨a, ha', ?_⟩
  intro e he hf x
  have he' := ENNReal.toReal_mono ENNReal.one_ne_top hf
  rw [ENNReal.toReal_one] at he'
  have hpow : e.toReal ^ (1/(n:ℝ)) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg he' (by positivity)
  have hN := paperNorm_pos n he (hf.trans_lt ENNReal.one_lt_top)
  have hcoe : a * paperNorm n e ^ (((n:ℝ)+1)/n) ≤ A := by
    rw [paperNorm_rpow hn]
    unfold a
    field_simp
    nlinarith
  rw [abs_div, abs_of_pos hN, Real.div_rpow (abs_nonneg _) hN.le,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hcoe (by positivity)

end CriticalMT
