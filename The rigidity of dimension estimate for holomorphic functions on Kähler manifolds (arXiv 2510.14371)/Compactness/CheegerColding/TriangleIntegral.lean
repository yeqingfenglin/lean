import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Integrating an almost calibrated segment

A pointwise error inequality keeps the derivative of the height with its
sign. Upon integration it cancels the leading squared speed term. Only
the endpoint calibration error and the mean square defects remain.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace CheegerColding



/-- The coefficient for a segment and all its joining radii of length ≤ L. -/
def triangleCost (L : ℝ) : ℝ := L * (8 + 2*L + 2*L^2 + L^4)

theorem triangleCost_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ triangleCost L := by
  unfold triangleCost
  positivity

/-- The derivative estimate before the almost calibration has been used.
Here a is the radial derivative along the segment, b the radial pairing
against the gradient of the height, and v the height derivative. -/
theorem triangle_derivative_bound {s L d r a b v e F u q : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ L) (hF : 0 ≤ F)
    (hcal : (a-d*b)^2 ≤ d^2 - 2*d*v + d^2*e)
    (hdef : (e-1)^2 ≤ F)
    (htay : (r*b-u)^2 ≤ r^4*F) (hlin : |u-q| ≤ 3*s^2) :
    s^3 * |2*r*a - 2*d*q| + (L*(2*s^2*d))*v ≤
      L*(8*s^4+2*s^2*d^2+d^2*s^4) + (L*(d^2+L^4))*F := by
  have hL := hd.trans hd'
  have h₁ : 2*s*|a-d*b| ≤ s^2 + (d^2-2*d*v+d^2*e) := by
    nlinarith only [sq_nonneg (s-|a-d*b|),sq_abs (a-d*b),hcal]
  have h₂ : 2*s*|r*b-u| ≤ s^2 + L^4*F := by
    have h := htay.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' 4) hF)
    nlinarith only [sq_nonneg (s-|r*b-u|),sq_abs (r*b-u),h]
  have h₃ : 2*s*|u-q| ≤ 6*s^2 := by
    calc
      _ ≤ 2*1*(3*s^2) := mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hlin
        (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h₄ : |2*r*a - 2*d*q| ≤ 2*L*(|a-d*b|+|r*b-u|+|u-q|) := by
    rw [show 2*r*a - 2*d*q = 2*r*(a-d*b) + 2*d*(r*b-u) + 2*d*(u-q) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_of_nonneg hr,
      abs_of_nonneg hd,mul_add]
    gcongr
  have h₅ : s * |2*r*a - 2*d*q| ≤ L*(8*s^2 + (d^2-2*d*v+d^2*e) + L^4*F) := by
    refine (mul_le_mul_of_nonneg_left h₄ hs.le).trans ?_
    rw [show s * (2*L*(|a-d*b|+|r*b-u|+|u-q|)) =
      L*(2*s*|a-d*b|+2*s*|r*b-u|+2*s*|u-q|) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) hL
  have h₆ : s^2 * (e-1) ≤ s^4+F := by
    nlinarith only [sq_nonneg (s^2-(e-1)),sq_nonneg (s^2),sq_nonneg (e-1),hdef]
  linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg s),
    mul_le_mul_of_nonneg_left h₆ (show 0 ≤ L*d^2 by positivity),
    mul_le_mul_of_nonneg_left (show s^2 ≤ 1 by nlinarith only [hs,hs'])
      (show 0 ≤ L*L^4*F by positivity)]

theorem unit_ac_increment {U : ℝ → ℝ} (hU : AbsolutelyContinuousOnInterval U 0 1) :
    IntegrableOn (deriv U) (Ioo (0:ℝ) 1) ∧
    (∫ t in Ioo (0:ℝ) 1, deriv U t) = U 1 - U 0 := by
  have h := hU.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    hU.intervalIntegrable_deriv,h⟩

theorem triangle_integral_bound {U H F : ℝ → ℝ} {s L d : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hd' : d ≤ L)
    (hU : AbsolutelyContinuousOnInterval U 0 1) (hH : AbsolutelyContinuousOnInterval H 0 1)
    (hF : IntegrableOn F (Ioo (0:ℝ) 1)) (hFI : (∫ t in Ioo (0:ℝ) 1, F t) ≤ s^4)
    (hend : d - (U 1 - U 0) ≤ s^2)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
        s^3 * |deriv H t| + (L*(2*s^2*d))*deriv U t ≤
        L*(8*s^4+2*s^2*d^2+d^2*s^4) + (L*(d^2+L^4))*F t) :
    |H 1 - H 0| ≤ triangleCost L * s := by
  have hL := hd.trans hd'
  obtain ⟨hUi,hUe⟩ := unit_ac_increment hU
  obtain ⟨hHi,hHe⟩ := unit_ac_increment hH
  let C := L*(8*s^4+2*s^2*d^2+d^2*s^4)
  let B := L*(d^2+L^4)
  let A := L*(2*s^2*d)
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hC : Integrable (fun _ => C) μ := integrableOn_const (by simp)
  have hh := integral_mono_ae ((hHi.abs.const_mul (s^3)).add (hUi.const_mul A))
    (hC.add (hF.const_mul B)) h
  have he : (∫ _x, C ∂μ) = C := by simp [μ,Real.volume_Ioo,Measure.real]
  simp only [Pi.add_apply] at hh
  rw [integral_add (hHi.abs.const_mul _) (hUi.const_mul _),integral_add hC (hF.const_mul _),
    he,integral_const_mul,integral_const_mul,integral_const_mul,hUe] at hh
  have hB : 0 ≤ B := by unfold B; positivity
  have hHi' : |H 1-H 0| ≤ ∫ t, |deriv H t| ∂μ := by
    rw [← hHe]
    exact abs_integral_le_integral_abs
  have h₀ : s^3*|H 1-H 0| ≤ L*(8+2*d+2*d^2+L^4)*s^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hFI hB
    have h₂ := mul_le_mul_of_nonneg_left hend (show 0 ≤ A by unfold A; positivity)
    dsimp only [C,B,A,μ] at hh h₁ h₂ hHi'
    linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left hHi' (by positivity : 0 ≤ s^3)]
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  refine h₀.trans ?_
  rw [show s^3 * (triangleCost L * s) = L*(8+2*L+2*L^2+L^4)*s^4 by unfold triangleCost; ring]
  gcongr

end CheegerColding
