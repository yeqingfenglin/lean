import KEBall.ComplexFlux
import KEBall.BrezisMerleDiscMass

/-! Lemma 4.1 with neighbourhood C¹ regularity and ordinary measures.
The gradient calculation for Lemma 2.3 follows BrezisMerleGreen in
HongyuChern/KE-ball-symmetry-lean (Apache 2.0). -/

set_option autoImplicit false
open MeasureTheory KEBall KEBallProbe Metric
open scoped ContDiff

namespace PaperAudit

theorem complex_divergence {n : ℕ} (hn : 0 < n)
    {U : Set (E n)} (hU : IsOpen U) (hsub : closedUnitBall n ⊆ U)
    {F : E n → Fin n → ℂ} (hF : ∀ i, ContDiffOn ℝ 1 (fun x => F x i) U) :
    (∫ x in unitBall n, (∑ i : Fin n, partialZ i (fun y => F y i) x).re) =
      (1/2 : ℝ) * ∫ θ : Sphere n,
        (∑ i : Fin n, F θ.1 i * star (complexCoord θ.1 i)).re ∂sphereMeasure n := by
  have hv : ContDiffOn ℝ 1 (fun x => complexVectorReal (F x)) U := by
    unfold complexVectorReal
    apply ContDiffOn.sum
    intro i _
    exact ((Complex.reCLM.contDiff.comp_contDiffOn (hF i)).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn (hF i)).smul contDiffOn_const)
  have hd (x : E n) (hx : x ∈ unitBall n) :
      euclideanDivergence (fun y => complexVectorReal (F y)) x =
        2 * (∑ i : Fin n, partialZ i (fun y => F y i) x).re :=
    euclideanDivergence_complexVectorReal
      (fun i => ((hF i).contDiffAt (hU.mem_nhds (hsub (ball_subset_closedBall hx)))).differentiableAt one_ne_zero)
  have h := integral_unitBall_divergence_of_contDiffOn hn hU hsub hv
  rw [setIntegral_congr_fun (show MeasurableSet (unitBall n) from measurableSet_ball) hd,
    integral_const_mul] at h
  have hr (θ : Sphere n) : inner ℝ θ.1 (complexVectorReal (F θ.1)) =
      (∑ i : Fin n, F θ.1 i * star (complexCoord θ.1 i)).re := by
    rw [inner_complexVectorReal]
    simp only [mul_comm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hr)] at h
  linarith only [h]

open InnerProductSpace
open scoped Gradient Laplacian

private theorem divergence_gradient_at {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ ∞ u x) : euclideanDivergence (∇ u) x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun _ _)]
  unfold euclideanDivergence
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.basisFun (Fin (2 * n)) ℝ i
  have hc (y : E n) : (∇ u y) i = fderiv ℝ u y e := by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  simp only [hc, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_clm_apply ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const e)]
  simp [e, ContinuousLinearMap.flip_apply]

/-- Lemma 2.3 in dimension one, even without a sign or boundary condition. -/
theorem disc_boundary_mass {u : E 1 → ℝ} (hs : SmoothNear (closedUnitBall 1) u) :
    (∫ x in unitBall 1, (complexHessian u x).det.re ∂volume0 1) =
      ∫ x : Sphere 1, boundarySlope u x.1 ∂sphere0 1 := by
  obtain ⟨U,hU,hu,hc⟩ := hs
  have hg' : ContDiffOn ℝ ∞ (∇ u) U :=
    (toDual ℝ (E 1)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hc.fderiv_of_isOpen hU (m := ∞) (by simp))
  have hg : ContDiffOn ℝ 1 (∇ u) U := hg'.of_le (by simp)
  have h := integral_unitBall_divergence_normalized_of_contDiffOn (by decide) hU hu hg
  have hd (x : E 1) (hx : x ∈ unitBall 1) :
      euclideanDivergence (∇ u) x = 4 * (complexHessian u x).det.re := by
    have hx' := hc.contDiffAt (hU.mem_nhds (hu (ball_subset_closedBall hx)))
    rw [divergence_gradient_at hx', BrezisMerle.complexHessian_det_re_eq_laplacian_div_four hx']
    ring
  have hb (x : Sphere 1) : inner ℝ x.1 (∇ u x.1) = 2 * boundarySlope u x.1 := by
    rw [real_inner_comm,inner_gradient_left,boundarySlope]
    ring
  rw [setIntegral_congr_fun (show MeasurableSet (unitBall 1) from measurableSet_ball) hd,
    integral_const_mul,Nat.cast_one,
    integral_congr_ae (Filter.Eventually.of_forall hb),integral_const_mul] at h
  linarith only [h]

end PaperAudit

#print axioms PaperAudit.complex_divergence
#print axioms PaperAudit.disc_boundary_mass
