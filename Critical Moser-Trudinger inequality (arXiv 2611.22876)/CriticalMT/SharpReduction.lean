import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharpness by duality

A uniform power-exponential upper bound with coefficient `a > n` would
improve the sharp logarithmic energy coefficient by a factor `(n/a)^n`.
This reduction works for any measure space and does not require the
potential to be finite everywhere.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace CriticalMT

/-- Energy coefficient forced by a power-exponential bound. -/
noncomputable def dualCoefficient (n : ℕ) (a : ℝ) : ℝ :=
  ((n : ℝ) / a) ^ n * ((n + 1 : ℝ) ^ (n + 1))⁻¹

theorem dualCoefficient_lt {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : (n : ℝ) < a) :
    dualCoefficient n a < ((n + 1 : ℝ) ^ (n + 1))⁻¹ := by
  have ha' : 0 < a := lt_trans (by positivity) ha
  exact mul_lt_of_lt_one_left (by positivity)
    (pow_lt_one₀ (by positivity) ((div_lt_one ha').mpr ha) hn.ne')

private theorem young_scalar {n : ℕ} (hn : 0 < n) {a R x : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hx : 0 ≤ x) :
    x ≤ dualCoefficient n a * R ^ (n+1) + a * (R⁻¹ * x) ^ (((n : ℝ)+1) / n) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hconj : Real.HolderConjugate ((n : ℝ)+1) (((n : ℝ)+1) / n) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith : 1 < (n : ℝ)+1)).mpr
      (by rw [add_sub_cancel_right])
  let r := (n : ℝ) / a
  let b := r * R / ((n : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 < b := by unfold b; positivity
  have h := Real.young_inequality_of_nonneg hb.le (by positivity : 0 ≤ R⁻¹ * x) hconj
  have he : (b : ℝ) ^ ((n : ℝ) + 1) = b ^ (n+1) := by
    rw [← Real.rpow_natCast b (n+1), Nat.cast_add, Nat.cast_one]
  rw [he] at h
  have h₁ : ((n : ℝ)+1) / r * (b ^ (n+1) / ((n : ℝ)+1)) =
      dualCoefficient n a * R ^ (n+1) := by
    change _ = r ^ n * ((n + 1 : ℝ) ^ (n + 1))⁻¹ * R ^ (n+1)
    unfold b
    rw [div_pow, mul_pow, pow_succ r]
    field_simp
  have h₂ (y : ℝ) : ((n : ℝ)+1) / r * (y / (((n : ℝ)+1) / n)) = a * y := by
    unfold r
    field_simp
  have h₃ : ((n : ℝ)+1) / r * (b * (R⁻¹ * x)) = x := by
    unfold b
    field_simp
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n : ℝ)+1) / r)
  rwa [h₃, mul_add, h₁, h₂] at hm

private theorem young_exp {n : ℕ} (hn : 0 < n) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (x : EReal) (hx : 0 ≤ x) :
    EReal.exp x ≤ ENNReal.ofReal (Real.exp (dualCoefficient n a * R ^ (n+1))) *
      EReal.exp ((a : EReal) *
        (((((R⁻¹ : ℝ) : EReal) * x).toENNReal ^ (((n : ℝ)+1) / n) : ℝ≥0∞) : EReal)) := by
  rw [← EReal.exp_coe, ← EReal.exp_add]
  apply EReal.exp_monotone
  have hq : 0 < ((n : ℝ)+1) / n := by positivity
  induction x with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hR), EReal.toENNReal_top,
      ENNReal.top_rpow_of_pos hq, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos ha,
      EReal.coe_add_top]
  | coe x =>
    have hx' : 0 ≤ x := by exact_mod_cast hx
    have hnon : 0 ≤ R⁻¹ * x := by positivity
    rw [← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_nonneg hnon hq.le,
      EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast Real.rpow_nonneg hnon (((n : ℝ)+1)/n)),
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact young_scalar hn ha hR hx'

/-- Rescaling a counterexample to a logarithmic bound gives a bounded-energy
counterexample to the prescribed exponential bound.  The extra unit in the
rescaling avoids having to assume that the initial energy is nonzero. -/
theorem sharp_reduction {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → EReal)
    (hu : ∀ᵐ x ∂μ, u x ≤ 0) {E : ℝ≥0∞} (hE : E < ⊤) (M : ℝ)
    (hpos : 0 < (∫⁻ x, EReal.exp (-u x) ∂μ).toReal)
    (hlog : dualCoefficient n a * E.toReal +
        (dualCoefficient n a + Real.log (max 1 M)) <
      Real.log (∫⁻ x, EReal.exp (-u x) ∂μ).toReal) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal (c ^ (n+1)) * E ≤ 1 ∧
      ENNReal.ofReal M <
        ∫⁻ x, EReal.exp ((a : EReal) *
          ((((-((c : EReal) * u x)).toENNReal ^ (((n : ℝ)+1) / n)) : ℝ≥0∞) : EReal)) ∂μ := by
  let R : ℝ := (E.toReal + 1) ^ (((n+1 : ℕ) : ℝ)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  have hpow : R ^ (n+1) = E.toReal + 1 :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)
  refine ⟨R⁻¹, inv_pos.mpr hR, ?_, ?_⟩
  · rw [inv_pow, hpow]
    have heq : ENNReal.ofReal ((E.toReal + 1)⁻¹ * E.toReal) =
        ENNReal.ofReal ((E.toReal + 1)⁻¹) * E := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hE.ne]
    rw [← heq, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  by_contra! hsmall
  let K := Real.exp (dualCoefficient n a * R ^ (n+1))
  let f := fun x => EReal.exp ((a : EReal) *
    ((((-(((R⁻¹ : ℝ) : EReal) * u x)).toENNReal ^ (((n : ℝ)+1) / n)) : ℝ≥0∞) : EReal))
  have hcomp : (∫⁻ x, EReal.exp (-u x) ∂μ) ≤ ENNReal.ofReal (K * max 1 M) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K * f x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hu] with x hx
        unfold f
        rw [mul_comm ((R⁻¹ : ℝ) : EReal), ← EReal.neg_mul, mul_comm (-u x)]
        exact young_exp hn ha hR (-u x) (EReal.neg_nonneg.mpr hx)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (by unfold K; positivity)]
        exact mul_le_mul_right (hsmall.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 M))) _
  have hK : 0 < K := Real.exp_pos _
  have hM : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp
  rw [ENNReal.toReal_ofReal (mul_pos hK hM).le] at hr
  have h := Real.log_le_log hpos hr
  rw [Real.log_mul hK.ne' hM.ne', show Real.log K = _ from Real.log_exp _, hpow] at h
  linarith

end CriticalMT
