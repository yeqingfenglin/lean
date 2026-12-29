import CheegerColding.TriangleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The radial first variation and the cosine law

Divide the squared distance, corrected by the two radial squares, by
the time parameter. Only the interval from a fixed positive time to
one is needed. Each error is estimated before integration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

def coneChord (t d b r : ℝ) : ℝ := (1-t)*b^2+t*r^2-t*(1-t)*d^2

def coneRemainder (d b : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  (r t ^ 2 - b^2)/t - t*d^2

theorem coneRemainder_deriv (d b : ℝ) {r : ℝ → ℝ} {t a : ℝ}
    (ht : 0 < t) (hr : HasDerivAt r a t) :
    t^2 * deriv (coneRemainder d b r) t = 2*t*r t*a-r t^2+b^2-(t*d)^2 := by
  have h := ((((hr.pow 2).sub_const (b^2)).div (hasDerivAt_id' t) ht.ne').sub
    ((hasDerivAt_id' t).mul_const (d^2)))
  change HasDerivAt (coneRemainder d b r) _ t at h
  rw [h.deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply,pow_one]
  field_simp
  ring

theorem coneRemainder_ac {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (d b : ℝ)
    {r : ℝ → ℝ} (hr : AbsolutelyContinuousOnInterval r s 1) :
    AbsolutelyContinuousOnInterval (coneRemainder d b r) s 1 := by
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc s 1) := by
    rw [uIcc_of_le hs']
    exact contDiffOn_id.inv (fun _ ht => (hs.trans_le ht.1).ne')
  have h₁ : ContDiff ℝ 1 (fun _ : ℝ => b^2) := contDiff_const
  have h₂ : ContDiff ℝ 1 (fun t : ℝ => t*d^2) := by fun_prop
  unfold coneRemainder
  simp only [div_eq_mul_inv,pow_two] at h₁ h₂ ⊢
  exact (((hr.mul hr).sub h₁.contDiffOn.absolutelyContinuousOnInterval).mul
    hc.absolutelyContinuousOnInterval).sub h₂.contDiffOn.absolutelyContinuousOnInterval

set_option maxHeartbeats 550000 in
theorem cone_derivative_bound {s t τ d b R r L a v w y f q : ℝ}
    (hs : 0 < s) (ht : s ≤ t) (hτ : 0 < τ) (hr : 0 ≤ r) (hl : r ≤ L) (hf : 0 ≤ f)
    (hd : t^2*q = 2*t*r*a-r^2+b^2-(t*d)^2)
    (hv : (t*a+v)^2 ≤ f)
    (htay : (r*v-(w-y)+r^2/2)^2 ≤ r^4*f)
    (hw : (w-(R^2-(t*d)^2)/2)^2 ≤ f)
    (hy : (y-(R^2-b^2)/2)^2 ≤ τ^2) :
    s^2 * τ * |q| ≤ (L+4)*τ^2 + (L+L^4+1)*f := by
  have hL := hr.trans hl
  have hmain : |t^2*q| ≤ 2*L*|t*a+v| + 2*|r*v-(w-y)+r^2/2| +
      2*|y-(R^2-b^2)/2| + 2*|w-(R^2-(t*d)^2)/2| := by
    rw [hd,show 2*t*r*a-r^2+b^2-(t*d)^2 = 2*r*(t*a+v) + (-2)*(r*v-(w-y)+r^2/2) +
      2*(y-(R^2-b^2)/2) + (-2)*(w-(R^2-(t*d)^2)/2) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_))
    simp only [abs_mul,abs_neg,abs_of_nonneg hr,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
  have hg (x e : ℝ) (hx : x^2 ≤ e) : 2*τ*|x| ≤ τ^2 + e := by
    linarith only [hx,sq_nonneg (τ-|x|),sq_abs x]
  have h₀ := hg _ _ (htay.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hl 4) hf))
  have h₁ := mul_le_mul_of_nonneg_left (hg _ _ hv) hL
  have h₂ := mul_le_mul_of_nonneg_left hmain hτ.le
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le ht 2)
    (show 0 ≤ τ*|q| by positivity)
  linarith only [h₀,h₁,h₂,h₃,hg _ _ hw,hg _ _ hy]

theorem cone_integral_bound {s τ L d b : ℝ} {r f : ℝ → ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hτ : 0 < τ) (hL : 0 ≤ L)
    (hr : AbsolutelyContinuousOnInterval r s 1)
    (hf : IntegrableOn f (Ioo s 1)) (hi : (∫ t in Ioo s 1, f t) ≤ τ^2)
    (h : ∀ᵐ t ∂volume.restrict (Ioo s 1),
      s^2 * τ * |deriv (coneRemainder d b r) t| ≤ (L+4)*τ^2 + (L+L^4+1)*f t) :
    s * |r s ^ 2 - coneChord s d b (r 1)| ≤ (2*L+5+L^4)*τ := by
  let H := coneRemainder d b r
  let A := (L+4)*τ^2
  let B := L+L^4+1
  have hH := coneRemainder_ac hs hs' d b hr
  have hI : IntegrableOn (deriv H) (Ioo s 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs').mp hH.intervalIntegrable_deriv
  have hA : IntegrableOn (fun _ => A) (Ioo s 1) volume := integrableOn_const (by simp)
  have hb := integral_mono_ae (hI.abs.const_mul (s^2*τ)) (hA.add (hf.const_mul B)) h
  simp only [Pi.add_apply] at hb
  rw [integral_add hA (hf.const_mul _),setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_const_mul] at hb
  have hV : volume.real (Ioo s 1) ≤ 1 := by
    rw [Real.volume_real_Ioo_of_le hs']
    linarith
  have he : |H 1 - H s| ≤ ∫ t in Ioo s 1, |deriv H t| := by
    have ht := hH.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hs',integral_Ioc_eq_integral_Ioo] at ht
    rw [← ht]
    exact abs_integral_le_integral_abs
  have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s^2*τ)
  have h₂ := mul_le_mul_of_nonneg_left hi (by unfold B; positivity : 0 ≤ B)
  have h₃ := mul_le_mul_of_nonneg_right hV (by unfold A; positivity : 0 ≤ A)
  have hdist : |r s ^ 2 - coneChord s d b (r 1)| = s * |H 1 - H s| := by
    rw [show s * |H 1-H s| = |s*(H 1-H s)| by rw [abs_mul,abs_of_pos hs]]
    rw [show r s ^ 2 - coneChord s d b (r 1) = -(s*(H 1 - H s)) by
      unfold H coneRemainder coneChord; field_simp; ring,abs_neg]
  rw [hdist]
  apply le_of_mul_le_mul_left _ hτ
  dsimp only [A,B] at hb h₂ h₃
  linarith only [hb,h₁,h₂,h₃]

end CheegerColding