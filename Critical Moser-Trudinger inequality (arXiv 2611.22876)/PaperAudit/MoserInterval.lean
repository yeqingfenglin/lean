import CriticalMT.Layers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The interval estimate in the one-dimensional Moser lemma. -/

set_option autoImplicit false
open CriticalMT MeasureTheory Set

namespace PaperAudit

private theorem moser_pointwise {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ((n : ℝ) + 1) * r * (y / levelRoot n n) ≤ 1 + r ^ (n + 1) * |y| ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hroot : 0 < levelRoot n n := by unfold levelRoot; positivity
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_abs_self y) hroot.le)
    (by positivity : 0 ≤ ((n : ℝ) + 1) * r)).trans ?_
  have hx : 0 ≤ (n : ℝ) * r * |y| / levelRoot n n := by positivity
  have hb := one_add_mul_sub_le_pow ((show (-1 : ℝ) ≤ 0 by norm_num).trans hx) (n + 1)
  rw [div_pow, mul_pow, mul_pow, levelRoot_pow, pow_succ (n : ℝ),
    mul_assoc ((n : ℝ) ^ n), mul_assoc ((n : ℝ) ^ n),
    mul_div_cancel_left₀ _ (by positivity)] at hb
  push_cast at hb
  apply (mul_le_mul_iff_right₀ hn').mp
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

/-- A single interval costs its length and the energy used on that interval. -/
theorem moser_interval {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hw : AbsolutelyContinuousOnInterval w a b)
    (hi : IntegrableOn (fun t => |deriv w t| ^ (n + 1)) (Ioc a b)) (hr : 0 < r) :
    ((n : ℝ) + 1) * r * ((w b - w a) / levelRoot n n) ≤
      (b - a) + r ^ (n + 1) * (∫ t in Ioc a b, |deriv w t| ^ (n + 1)) := by
  have h₁ := (hw.intervalIntegrable_deriv.div_const (levelRoot n n)).const_mul
    (((n : ℝ) + 1) * r)
  have h₂ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi).const_mul
    (r ^ (n + 1))
  have h₀ : IntervalIntegrable (fun _ => (1 : ℝ)) volume a b := intervalIntegrable_const
  have h := intervalIntegral.integral_mono hab h₁ (h₀.add h₂)
    (fun t => moser_pointwise hn hr (deriv w t))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    hw.integral_deriv_eq_sub, intervalIntegral.integral_add h₀ h₂,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab] at h
  exact h

end PaperAudit

#print axioms PaperAudit.moser_interval
