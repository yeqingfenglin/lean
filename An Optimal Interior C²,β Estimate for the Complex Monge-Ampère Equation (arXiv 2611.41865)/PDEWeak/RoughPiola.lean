import KEBall.DirichletCofactorContraction
import KEBall.DirichletCofactorHessian

/-!
# Cofactor integration by parts on open sets

The potential defining the cofactor matrix is smooth. The function acted on
by the linearization needs only two continuous derivatives on the open set.
This distinction matters for the Green averages in Section 4.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Filter Set KEBall InnerProductSpace
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise
noncomputable section

namespace PDEWeak.Rough

variable {n : ℕ} {w q ψ : E n → ℝ} {x : E n}
local notation "b" => EuclideanSpace.basisFun (Fin (2 * n)) ℝ

private theorem smooth_operator (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (dirichletCofactorOperator w) :=
  contDiffOn_univ.mp (dirichletCofactorOperator_contDiffOn isOpen_univ hw.contDiffOn)

/-- Piola's identity for each constant real column. -/
theorem piola_column (hw : ContDiff ℝ ∞ w) (hp : (complexHessian w x).PosDef)
    (v : E n) :
    euclideanDivergence (fun y => dirichletCofactorOperator w y v) x = 0 := by
  let l : E n →L[ℝ] ℝ := innerSL ℝ v
  have hg (y : E n) : ∇ (l : E n → ℝ) y = v := by
    apply ext_inner_right ℝ
    intro e
    rw [inner_gradient_left, l.hasFDerivAt.fderiv]
    rfl
  have hC : ContDiffAt ℝ ∞ (fun y => (w y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hw.contDiffAt
  have hd : IsUnit (complexHessian w x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hP (j : Fin n) :
      (∑ i : Fin n, partialZ i (fun y => (complexHessian w y).adjugate j i) x) = 0 :=
    cofactor_divergence_at hC realDirection imagDirection hd j
  have h := cofactorRealField_divergence_of_piola hw.contDiffAt l.contDiff.contDiffAt hP
  have he : cofactorRealField w l = fun y => (2 : ℝ) • dirichletCofactorOperator w y v := by
    funext y
    rw [cofactorRealField_eq_two_smul_operator l.differentiableAt, hg]
  have hV : DifferentiableAt ℝ (fun y => dirichletCofactorOperator w y v) x :=
    ((smooth_operator hw).differentiable (by simp) x).clm_apply (differentiableAt_const _)
  rw [he, euclideanDivergence_smul (differentiableAt_const (2 : ℝ)) hV] at h
  simpa [complexHessian_continuousLinearMap] using h

private theorem divergence_sum {ι : Type*} [Fintype ι] {V : ι → E n → E n}
    (hV : ∀ i, DifferentiableAt ℝ (V i) x) :
    euclideanDivergence (fun y => ∑ i, V i y) x =
      ∑ i, euclideanDivergence (V i) x := by
  unfold euclideanDivergence
  rw [Finset.sum_comm (f := fun i j => fderiv ℝ (fun y => V i y j) x (b j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd (i : ι) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => V i y j) x :=
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ).differentiableAt.comp x (hV i)
  have hh (y : E n) : (∑ i, V i y) j = ∑ i, V i y j :=
    map_sum (EuclideanSpace.proj j : E n →L[ℝ] ℝ) (fun i => V i y) Finset.univ
  simp only [hh, fderiv_fun_sum hd, sum_apply]

/-- The divergence of the real flux agrees with the complex linearization. -/
theorem piola_flux (hw : ContDiff ℝ ∞ w) (hp : (complexHessian w x).PosDef)
    (hq : ContDiffAt ℝ 2 q x) :
    euclideanDivergence (fun y => dirichletCofactorOperator w y (∇ q y)) x =
      ((complexHessian w x).adjugate * complexHessian q x).trace.re := by
  let d (i : Fin (2*n)) (y : E n) := fderiv ℝ q y (b i)
  let V (i : Fin (2*n)) (y : E n) := dirichletCofactorOperator w y (b i)
  have hD : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (i) : DifferentiableAt ℝ (d i) x := hD.clm_apply (differentiableAt_const _)
  have hV (i) : DifferentiableAt ℝ (V i) x :=
    ((smooth_operator hw).differentiable (by simp) x).clm_apply (differentiableAt_const _)
  have he : (fun y => dirichletCofactorOperator w y (∇ q y)) =
      fun y => ∑ i, d i y • V i y := by
    funext y
    have hrepr (i) : (b).repr (∇ q y) i = d i y := by
      rw [EuclideanSpace.basisFun_repr, ← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
    conv_lhs => rw [← (b).sum_repr (∇ q y)]
    simp only [map_sum, map_smul, hrepr, V]
  rw [he, divergence_sum (V := fun i y => d i y • V i y) (fun i => (hd i).smul (hV i)),
    ← complexHessianOfRealBilinear_eq hq, ← dirichletBilinearContraction_cofactor]
  unfold dirichletBilinearContraction
  refine Finset.sum_congr rfl fun i _ => ?_
  have hzero : euclideanDivergence (V i) x = 0 := piola_column hw hp (b i)
  rw [euclideanDivergence_smul (hd i) (hV i), hzero, mul_zero, zero_add, show
    fderiv ℝ (d i) x = (realHessian q x).flip (b i) by
      unfold d realHessian
      rw [fderiv_clm_apply hD (differentiableAt_const (b i))]
      simp]
  rw [dirichletCofactorOfMatrix_complexHessian]
  rfl

/-- Local Green identity for the cofactor field and a C² input. -/
theorem piola_integral {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x ∈ Ω, (complexHessian w x).PosDef)
    (hq : ContDiffOn ℝ 2 q Ω) (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hi : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, inner ℝ (dirichletCofactorOperator w x (∇ q x)) (∇ ψ x)) =
      -∫ x in Ω, ψ x * ((complexHessian w x).adjugate * complexHessian q x).trace.re := by
  let F (y : E n) := dirichletCofactorOperator w y (∇ q y)
  have hVi (i : Fin (2 * n)) (x : E n) (hx : x ∈ tsupport ψ) :
      ContDiffAt ℝ 1 (fun y => F y i) x := by
    have hgrad : ContDiffAt ℝ 1 (∇ q) x :=
      (toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
        ((hq.contDiffAt (hΩ.mem_nhds (hi hx))).fderiv_right (by norm_num))
    exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (((smooth_operator hw).of_le (by simp)).contDiffAt.clm_apply hgrad)
  have h := Poincare.integral_mul_coordinate_divergence (hψ.of_le (by simp)) hs hVi
  have hsum (x : E n) :
      (∑ i, fderiv ℝ ψ x (b i) * F x i) = inner ℝ (F x) (∇ ψ x) := by
    simp only [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
    simp only [PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp_rw [hsum] at h
  have hcut : (∫ x in Ω, inner ℝ (F x) (∇ ψ x)) = ∫ x, inner ℝ (F x) (∇ ψ x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hmem => hx (hi (tsupport_fderiv_subset ℝ hmem)))
    rw [real_inner_comm, inner_gradient_left, hd]
    rfl
  have hcut' : (∫ x in Ω, ψ x * euclideanDivergence F x) =
      ∫ x, ψ x * euclideanDivergence F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (hi hmem)), zero_mul]
  change (∫ x, ψ x * euclideanDivergence F x) = -∫ x, inner ℝ (F x) (∇ ψ x) at h
  change (∫ x in Ω, inner ℝ (F x) (∇ ψ x)) = _
  rw [hcut, ← neg_neg (∫ x, inner ℝ (F x) (∇ ψ x)), ← h, ← hcut']
  congr 1
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  exact congrArg (ψ x * ·) (piola_flux hw (hp x hx) (hq.contDiffAt (hΩ.mem_nhds hx)))

end PDEWeak.Rough
