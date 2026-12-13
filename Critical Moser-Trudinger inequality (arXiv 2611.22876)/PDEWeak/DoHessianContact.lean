import PDEWeak.DoLevi
import PDEWeak.TouchPSD

/-!
# Levi inequality at a two-point spatial contact

Moving the two points by the same vector keeps their distance fixed.
The nonnegative test arising from this motion touches zero at the
first point. Its complex Hessian contains the positive gradient term
from the square of the potential.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter TopologicalSpace
open scoped Topology ComplexOrder ContDiff
open KEBall.BedfordTaylor (isSmoothPshOn_of_coordinateHessian)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

variable {n : ℕ} {u : ComplexModel n → ℝ} {x y : ComplexModel n}

/-- A nonnegative germ that vanishes at the base point has semipositive
complex Hessian. Apply the upper-contact criterion to the zero function. -/
private theorem do_nonnegative_hessian (hx : ContDiffAt ℝ 2 u x)
    (he : u x = 0) (hm : ∀ᶠ z in 𝓝 x, 0 ≤ u z) :
    (complexHessian u x).PosSemidef := by
  have hs : IsSmoothPshOn (⊤ : Opens (ComplexModel n)) (fun _ => 0) := by
    apply isSmoothPshOn_of_coordinateHessian contDiffOn_const
    intro z _
    rw [complexHessian_const]
    exact Matrix.PosSemidef.zero
  exact (BTSolution.of_smooth hs).upper_psd_at continuousOn_const (x := x) (by simp) hx he hm

private theorem do_hessian_sub {v : ComplexModel n → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    complexHessian (u - v) x = complexHessian u x - complexHessian v x := by
  have hd : ContDiffAt ℝ 2 ((-1 : ℝ) • v) x := hv.const_smul (-1 : ℝ)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, complexHessian_add hu hd,
    complexHessian_smul hv, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]

/-- The spatial matrix inequality for the weighted gradient test. -/
theorem do_hessian_contact {D K : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y)
    (he : u y-u x = D*(K-‖x‖^2-(u x)^2))
    (hm : ∀ᶠ z in 𝓝 x, u (z+(y-x))-u z ≤ D*(K-‖z‖^2-(u z)^2)) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧
      (∀ v : ComplexModel n, (fderiv ℝ u x v)^2 ≤ 2 * B.trace.re * ‖v‖^2) ∧
      (complexHessian u x + D • ((-(2*u x)) • complexHessian u x - (1+B)) -
        complexHessian u y).PosSemidef := by
  obtain ⟨B,hB,hv,hH⟩ := do_square_levi hx
  refine ⟨B,hB,hv,?_⟩
  let c := fun _ : ComplexModel n => K
  let q := fun z : ComplexModel n => ‖z‖^2
  let s := fun z : ComplexModel n => (u z)^2
  let f := fun z => u (z+(y-x))
  let w := c-q-s
  have hxy : x+(y-x) = y := by abel
  have hy' : ContDiffAt ℝ 2 u (x+(y-x)) := by rwa [hxy]
  have hf : ContDiffAt ℝ 2 f x := hy'.comp x (contDiffAt_id.add contDiffAt_const)
  have hc : ContDiffAt ℝ 2 c x := contDiffAt_const
  have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
  have hs : ContDiffAt ℝ 2 s x := hx.pow 2
  have h₁ : ContDiffAt ℝ 2 (c-q) x := hc.sub hq
  have hw : ContDiffAt ℝ 2 w x := h₁.sub hs
  have hd : ContDiffAt ℝ 2 (D • w) x := hw.const_smul D
  have h₂ : ContDiffAt ℝ 2 (u+D • w) x := hx.add hd
  have hh : (complexHessian (u+D • w-f) x).PosSemidef := by
    apply do_nonnegative_hessian (h₂.sub hf)
    · change u x + D*(K-‖x‖^2-(u x)^2) - u (x+(y-x)) = 0
      rw [hxy]
      linarith only [he]
    · filter_upwards [hm] with z hz
      change 0 ≤ u z + D*(K-‖z‖^2-(u z)^2) - u (z+(y-x))
      linarith only [hz]
  have hW : complexHessian w x = (-(2*u x)) • complexHessian u x - (1+B) := by
    unfold w
    rw [do_hessian_sub h₁ hs, do_hessian_sub hc hq, show complexHessian c x = 0 from
      complexHessian_const K x, show complexHessian q x = 1 from complexHessian_norm_sq x,
      show complexHessian s x = _ from hH, neg_smul]
    abel
  have hF : complexHessian f x = complexHessian u y := by
    unfold f
    rw [do_shift_hessian (y-x) hy', hxy]
  rw [do_hessian_sub h₂ hf, complexHessian_add hx hd, complexHessian_smul hw, hW, hF] at hh
  exact hh

end PDEWeak
