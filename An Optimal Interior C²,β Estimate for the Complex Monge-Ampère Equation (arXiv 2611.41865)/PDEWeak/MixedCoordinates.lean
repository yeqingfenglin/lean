import InteriorCMA.RadialFlux
import InteriorCMA.ClassicalMixed
import PshLines.FirstPass.SmoothPshHessian

/-!
# Ellipsoidal coordinates for the mixed trace operator

The PshLines convention identifies the quadratic form of the complex
Hessian with the Levi form on the conjugate vector. Thus the change of
coordinates uses the transpose of the Hermitian square root.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Filter Laplacian InnerProductSpace InteriorCMA
open PshLines (leviForm realHessian_comp_affine)
open PshLines.FirstPass (ComplexModel complexHessian_dotProduct_mulVec_eq_leviForm)
open PshLines.FirstPass.MongeAmpere (complexHessian coordinateVector complexHessian_diagonal_re)
open scoped Topology Matrix ComplexOrder MatrixOrder
noncomputable section
namespace PDEWeak

variable {n : ℕ}

private theorem transpose_coordinates (S : Herm n) (hS : S.IsHermitian) (hu : IsUnit S) :
    ∃ A : ComplexModel n ≃L[ℂ] ComplexModel n, ∀ i : Fin n,
      A (coordinateVector i) = ∑ j, ((S j i).re • coordinateVector j -
        (S j i).im • (Complex.I • coordinateVector j)) := by
  let L : ComplexModel n →ₗ[ℂ] ComplexModel n := Matrix.toLpLin 2 2 Sᵀ
  have hi : Function.Injective L := by
    intro x y h
    apply (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).injective
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose S).mpr hu)
      (congrArg WithLp.ofLp h)
  let A := (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨A, fun i => ?_⟩
  have hc (j : Fin n) : A (coordinateVector i) j = S i j := by
    change (Sᵀ *ᵥ Pi.single i 1) j = S i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr (A (coordinateVector i))]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_repr, hc, EuclideanSpace.basisFun_apply]
  simp only [coordinateVector, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← sub_smul]
  congr 1
  rw [← hS.apply i j]
  apply Complex.ext <;> simp

private theorem levi_diagonal (S : Herm n) (hS : S.IsHermitian)
    (A : ComplexModel n ≃L[ℂ] ComplexModel n)
    (hA : ∀ i : Fin n, A (coordinateVector i) = ∑ j, ((S j i).re • coordinateVector j -
      (S j i).im • (Complex.I • coordinateVector j)))
    {v : ComplexModel n → ℝ} {x : ComplexModel n} (hv : ContDiffAt ℝ 2 v x) (i : Fin n) :
    leviForm v x (A (coordinateVector i)) =
      (S * (complexHessian v x * S) |>.diag i).re := by
  let w := fun j => S j i
  have he : star w ⬝ᵥ ((complexHessian v x).mulVec w) =
      (leviForm v x (∑ j, ((S j i).re • coordinateVector j -
        (S j i).im • (Complex.I • coordinateVector j))) : ℂ) :=
    complexHessian_dotProduct_mulVec_eq_leviForm hv w
  have hw : star w = S i := funext (fun j => hS.apply i j)
  rw [← hA, hw] at he
  exact (congrArg Complex.re he).symm

private theorem mixed_coordinates_global (S : Herm n) (hS : S.IsHermitian)
    (A : ComplexModel n ≃L[ℂ] ComplexModel n)
    (hA : ∀ i : Fin n, A (coordinateVector i) = ∑ j, ((S j i).re • coordinateVector j -
      (S j i).im • (Complex.I • coordinateVector j)))
    {v : ComplexModel n → ℝ} (hv : ContDiff ℝ 2 v) (p y : ComplexModel n) :
    Δ (fun x => v (p + A x)) y = 4 * (S * S * complexHessian v (p + A y)).trace.re := by
  let B := (A.restrictScalars ℝ).toContinuousLinearMap
  have hc : ContDiff ℝ 2 (fun x => v (p + A x)) := hv.comp (contDiff_const.add B.contDiff)
  rw [laplacian_trace hc, ← Matrix.trace_mul_cycle S (complexHessian v (p + A y)) S,
    Matrix.mul_assoc]
  congr 1
  simp only [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, complexHessian_diagonal_re, ← levi_diagonal S hS A hA hv.contDiffAt i]
  change leviForm (fun x => v (p + B x)) y _ = _
  rw [leviForm, realHessian_comp_affine hv, realHessian_comp_affine hv]
  have hI (z : ComplexModel n) : B (Complex.I • z) = Complex.I • A z := map_smul A _ _
  rw [hI]
  rfl

/-- The mixed trace is an ordinary Laplacian in fixed linear coordinates,
up to the real-to-complex factor four. Only the germ of the test needs
to be twice continuously differentiable. -/
theorem mixed_coordinates (M : Herm n) (hM : M.PosDef) :
    ∃ A : ComplexModel n ≃L[ℝ] ComplexModel n, ∀ (v : ComplexModel n → ℝ) (p y : ComplexModel n),
      ContDiffAt ℝ 2 v (p + A y) →
        Δ (fun x => v (p + A x)) y = 4 * (M * complexHessian v (p + A y)).trace.re := by
  let S := CFC.sqrt M
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : S * S = M := by
    rw [← sq]
    exact CFC.sq_sqrt M hM.posSemidef.nonneg
  have hu : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    rw [← hsq, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  obtain ⟨A,hA⟩ := transpose_coordinates S hp.isHermitian hu
  refine ⟨A.restrictScalars ℝ, ?_⟩
  intro v p y hv
  let z := p + A y
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hv.eventually (by norm_num))
  let φ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let u (x : ComplexModel n) := φ x * v x
  have hc : ContDiff ℝ 2 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball z r
    · exact φ.contDiff.contDiffAt.mul (hs hx)
    have hx' : φ.rOut < dist x z := by
      change r/2 < dist x z
      rw [mem_ball,not_lt] at hx
      linarith
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto x).eventually
      (lt_mem_nhds hx')] with w hw
    change φ.rOut < dist w z at hw
    unfold u
    rw [φ.zero_of_le_dist hw.le,zero_mul]
  have he : u =ᶠ[𝓝 z] v := by
    filter_upwards [closedBall_mem_nhds z (by positivity : 0 < r/4)] with x hx
    unfold u
    rw [φ.one_of_mem_closedBall hx,one_mul]
  have he' : (fun x => u (p + A x)) =ᶠ[𝓝 y] (fun x => v (p + A x)) :=
    he.comp_tendsto ((continuous_const.add A.continuous).tendsto y)
  have hh : complexHessian u z = complexHessian v z := by
    rw [← complexPart_eq,← complexPart_eq,he.fderiv.fderiv_eq]
  have h := mixed_coordinates_global S hp.isHermitian A hA hc p y
  rw [hsq, (laplacian_congr_nhds he').eq_of_nhds, hh] at h
  exact h

end PDEWeak
