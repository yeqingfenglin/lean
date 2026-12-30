import Applications.RadialFrequencyProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation with respect to scale

The height and energy use the same compact spatial region. Their
densities have continuous derivatives on each positive scale slab.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

def height (β R u f t : ℝ) : ℝ :=
  t^(-β) * (weight (u/(t*R)^2) * f^2)

def mass (β R u q t : ℝ) : ℝ :=
  t^(-β) * ((t*R)^2 * kernel (u/(t*R)^2) * q)

def flux (β α R u f q t : ℝ) : ℝ :=
  2 * mass β R u q t - 2*α * height β R u f t

def dHeight (β R u f t : ℝ) : ℝ :=
  let z := u/(t*R)^2
  t^(-β)/t * ((-β*weight z - 2*z*deriv weight z)*f^2)

def dMass (β R u q t : ℝ) : ℝ :=
  let z := u/(t*R)^2
  t^(-β)/t * ((t*R)^2 * ((2-β)*kernel z + 2*z*weight z) * q)

def dFlux (β α R u f q t : ℝ) : ℝ :=
  2 * dMass β R u q t - 2*α * dHeight β R u f t

variable {t R : ℝ}

private theorem radius_deriv (ht : 0 < t) (hr : 0 < R) (u : ℝ) :
    HasDerivAt (fun s => u/(s*R)^2) (-2*(u/(t*R)^2)/t) t := by
  have h := (hasDerivAt_const t u).div (((hasDerivAt_id' t).mul_const R).pow 2) (by dsimp; positivity)
  convert! h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem power_deriv (ht : 0 < t) (β : ℝ) :
    HasDerivAt (fun s : ℝ => s^(-β)) (-β*t^(-β)/t) t := by
  convert! (hasDerivAt_id' t).rpow_const (p:=-β) (Or.inl ht.ne') using 1
  rw [Real.rpow_sub_one ht.ne']
  ring

theorem height_deriv (ht : 0 < t) (hr : 0 < R) (β u f : ℝ) :
    HasDerivAt (height β R u f) (dHeight β R u f t) t := by
  have h := (weight_smooth.differentiable (by simp) (u/(t*R)^2)).hasDerivAt.comp t
    (radius_deriv ht hr u)
  convert! (power_deriv ht β).mul (h.mul_const (f^2)) using 1
  unfold dHeight
  simp only [Function.comp_apply]
  ring

theorem mass_deriv (ht : 0 < t) (hr : 0 < R) (β u q : ℝ) :
    HasDerivAt (mass β R u q) (dMass β R u q t) t := by
  have h := (kernel_hasDeriv (u/(t*R)^2)).comp t (radius_deriv ht hr u)
  have h' := (((hasDerivAt_id' t).mul_const R).pow 2).mul h
  convert! (power_deriv ht β).mul (h'.mul_const q) using 1
  unfold dMass
  simp only [Function.comp_apply,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

theorem flux_deriv (ht : 0 < t) (hr : 0 < R) (β α u f q : ℝ) :
    HasDerivAt (flux β α R u f q) (dFlux β α R u f q t) t :=
  ((mass_deriv ht hr β u q).const_mul 2).sub ((height_deriv ht hr β u f).const_mul (2*α))

end CheegerColding.RadialFrequency
