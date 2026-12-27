import KEBall.BedfordTaylorSmoothMeasure
import KEBall.DirichletSobolevClassical

/-!
# Change of complex Hessian coordinates at a C² point

This adapts KEBall.BedfordTaylorSmoothMeasure to finite regularity by
using KEBall.complexHessian_real_entry_C2. Both the mean field equation
and interior regularity use this coordinate identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open KEBall KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)
open Set
open scoped ContDiff
namespace PDEWeak

local notation "modelHessian" => PshLines.FirstPass.MongeAmpere.complexHessian

variable {n : ℕ} {w : E n → ℝ}

private theorem model_second_derivative (w : E n → ℝ) (z v b : ComplexModel n) :
    PshLines.realHessian (w ∘ (complexCoordinates n).symm) z v b =
      KEBall.realHessian w ((complexCoordinates n).symm z)
        ((complexCoordinates n).symm v) ((complexCoordinates n).symm b) := by
  let e := (complexCoordinates n).symm.toContinuousLinearEquiv
  have h := e.iteratedFDerivWithin_comp_right w
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set (E n))) (mem_univ (e z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hvec : (fun i => e (![v, b] i)) = ![e v, e b] := by
    ext i
    fin_cases i <;> rfl
  change PshLines.realHessian (w ∘ e) z v b = KEBall.realHessian w (e z) (e v) (e b)
  simp only [PshLines.realHessian, h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hvec, iteratedFDeriv_two_apply, KEBall.realHessian]
  rfl

/-- Change of Hessian coordinates under pointwise C² regularity. -/
theorem complexHessian_coordinates_two {x : E n} (hw : ContDiffAt ℝ 2 w x) :
    modelHessian (w ∘ (complexCoordinates n).symm) (complexCoordinates n x) =
      KEBall.complexHessian w x := by
  have hre (j : Fin n) :
      (complexCoordinates n).symm (EuclideanSpace.single j (1 : ℂ)) = realDirection j := by
    rw [← complexCoordinates_realDirection, LinearIsometryEquiv.symm_apply_apply]
  have him (j : Fin n) :
      (complexCoordinates n).symm (Complex.I • EuclideanSpace.single j (1 : ℂ)) = imagDirection j := by
    rw [← complexCoordinates_imagDirection, LinearIsometryEquiv.symm_apply_apply]
  ext i j : 1
  rw [PshLines.FirstPass.MongeAmpere.complexHessian, KEBall.complexHessian_real_entry_C2 hw]
  simp only [model_second_derivative, LinearIsometryEquiv.symm_apply_apply,
    PshLines.FirstPass.MongeAmpere.coordinateVector, hre, him]
  push_cast
  ring

/-- Pull the real bilinear Hessian back through the real-linear isometry. -/
theorem realHessian_complexCoordinates (u : ComplexModel n → ℝ) (x v b : E n) :
    fderiv ℝ (fderiv ℝ (u ∘ complexCoordinates n)) x v b =
      fderiv ℝ (fderiv ℝ u) (complexCoordinates n x) (complexCoordinates n v)
        (complexCoordinates n b) := by
  let e := complexCoordinates n
  have he : (u ∘ e) ∘ e.symm = u := by funext y; simp
  have h := model_second_derivative (u ∘ e) (e x) (e v) (e b)
  rw [he,PshLines.realHessian_eq_fderiv,e.symm_apply_apply,e.symm_apply_apply,
    e.symm_apply_apply] at h
  exact h.symm

end PDEWeak
