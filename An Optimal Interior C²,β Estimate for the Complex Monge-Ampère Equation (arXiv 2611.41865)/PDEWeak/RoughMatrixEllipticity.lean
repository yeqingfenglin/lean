import PDEWeak.RoughMatrixLp
import InteriorCMA.OriginalData
import KEBall.DirichletTraceEllipticity
import KEBall.DirichletRotations

/-!
# Quantitative ellipticity of the weak complex Hessian

On the full ball of radius 3/2 the determinant and trace bounds hold
simultaneously. They control the complex Hessian and its real cofactor
without using any bound on the real Hessian of the potential.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open MeasureTheory Metric Matrix InteriorCMA
open scoped ComplexOrder MatrixOrder RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open KEBall (E complexCoord dirichletCofactorOfMatrix)
noncomputable section
namespace PDEWeak.Rough

variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ}
  {B m : ℝ} {U : ComplexModel n → Herm n}

private theorem upper_of_eigenvalues {A : Herm n} (hA : A.IsHermitian)
    (hu : ∀ i, hA.eigenvalues i ≤ B) : A ≤ B • (1 : Herm n) := by
  let V := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ V
  have hF : F D = A := hA.spectral_theorem.symm
  have hh : ((B:ℂ) • (1 : Herm n) - D).PosSemidef := by
    have hd : (B:ℂ) • (1 : Herm n) - D =
        Matrix.diagonal (fun i => ((B - hA.eigenvalues i : ℝ) : ℂ)) := by
      ext i j : 1
      by_cases hij : i = j
      · subst j
        simp [D]
      · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hd, Matrix.posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hu i))
  have he : F ((B:ℂ) • (1 : Herm n) - D) = B • 1 - A := by
    rw [map_sub, map_smul, map_one, hF]
    congr 1
  rw [Matrix.le_iff, ← he]
  exact hh.mul_mul_conjTranspose_same (V : Herm n)

/-- Use the actual determinant for the lower eigenvalue bound before
multiplying by the determinant. This gives a cofactor upper bound
independent of the positive density floor. -/
theorem cofactor_quadratic_bounds {A : Herm n} (hA : A.PosDef) (hB : 0 < B)
    (ht : A.trace.re ≤ B) (v : E n) :
    (A.det.re / (4*B)) * ‖v‖^2 ≤ ⟪dirichletCofactorOfMatrix A v, v⟫ ∧
      ⟪dirichletCofactorOfMatrix A v, v⟫ ≤ (B^(n-1)/4) * ‖v‖^2 := by
  have hd : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have he := KEBall.eigenvalues_bounds_of_posDef_det_trace hA hB le_rfl ht
  have h := KEBall.inverse_complex_quadratic_bounds_of_eigenvalues hA
    (show 0 < A.det.re / B^(n-1) by positivity) he (star (complexCoord v))
  have hm : (star (star (complexCoord v)) ⬝ᵥ star (complexCoord v)).re = ‖v‖^2 := by
    rw [star_star, dotProduct_comm]
    have he' := KEBall.sum_star_complexCoord_mul v
    change star (complexCoord v) ⬝ᵥ complexCoord v = _ at he'
    rw [he', Complex.ofReal_re]
  rw [hm, star_star] at h
  have hr : ⟪dirichletCofactorOfMatrix A v, v⟫ =
      (8:ℝ)⁻¹ * KEBall.hermitianRealification A.adjugate v v := by
    unfold dirichletCofactorOfMatrix
    rw [_root_.smul_apply, real_inner_smul_left]
    congr 1
    exact congrArg (fun F : E n →L[ℝ] ℝ => F v)
      ((InnerProductSpace.toDual ℝ (E n)).apply_symm_apply
        (KEBall.hermitianRealification A.adjugate v))
  rw [hr, KEBall.hermitianRealification_eq_re_dotProduct, KEBall.adjugate_eq_det_smul_inv hA,
    KEBall.posDef_det_eq_ofReal_re hA, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · have hl := mul_le_mul_of_nonneg_left h.1 hd.le
    rw [show A.det.re / (4*B) = A.det.re * B⁻¹ / 4 by ring]
    linarith only [hl]
  have hu := mul_le_mul_of_nonneg_left h.2 hd.le
  rw [← mul_assoc, show A.det.re * (A.det.re / B^(n-1))⁻¹ = B^(n-1) by field_simp] at hu
  linarith only [hu]

/-- The constants of the real divergence form operator use the convention
that the complex Hessian of the squared norm is the identity. -/
theorem cofactor_bounds {A : Herm n} (hA : A.PosDef) (hB : 0 < B) (ht : A.trace.re ≤ B)
    (hd : m ≤ A.det.re) :
    ‖dirichletCofactorOfMatrix A‖ ≤ B^(n-1)/4 ∧
      ∀ v : E n, (m / (4*B)) * ‖v‖^2 ≤ ⟪dirichletCofactorOfMatrix A v, v⟫ := by
  have h := cofactor_quadratic_bounds hA hB ht
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro x y hx hy
    change ⟪dirichletCofactorOfMatrix A x, y⟫ ≤ _
    have h₁ := (h (x+y)).2
    have h₂ : 0 ≤ ⟪dirichletCofactorOfMatrix A (x-y), x-y⟫ :=
      (show 0 ≤ A.det.re / (4*B) * ‖x-y‖^2 from mul_nonneg
        (div_nonneg (Complex.nonneg_iff.mp hA.posSemidef.det_nonneg).1
          (by positivity)) (sq_nonneg _)).trans (h (x-y)).1
    have h₃ : ‖x+y‖^2 ≤ 4 := by
      have hh := norm_add_le x y
      rw [hx, hy] at hh
      nlinarith [norm_nonneg (x+y)]
    have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      KEBall.dirichletCofactorOfMatrix_symmetric hA.isHermitian y x] at h₄
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      KEBall.dirichletCofactorOfMatrix_symmetric hA.isHermitian y x] at h₂
    linarith only [h₂, h₄]
  exact fun v => (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd
    (by positivity : 0 ≤ 4*B)) (sq_nonneg _)).trans (h v).1

/-- An explicit choice of the two constants for the weak Harnack estimate,
where a denotes the lower bound for the determinant itself. -/
theorem explicit_bounds {a : ℝ} (ha : 0 < a) (hB : 0 < B) :
    Bounds n a B (a / (4*B)) (B^(n-1)/4) :=
  fun _ hs ht hd => cofactor_bounds (positive_of_det hs ha hd) hB ht hd

/-- The determinant identity, the two matrix inequalities and all the
eigenvalue and cofactor bounds hold off a single null set. The only
density hypothesis is the almost everywhere lower bound on its root. -/
theorem MatrixApproximation.ellipticity [NeZero n] (h : MatrixApproximation o u f B U)
    (hm : 0 < m) (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) :
    ∀ᵐ z ∂volume.restrict (ball o (3/2)), ∃ hp : (U z).PosDef,
      (U z).det.re = f z ∧ m^n ≤ f z ∧ (U z).trace.re ≤ B ∧
      (m^n / B^(n-1)) • (1 : Herm n) ≤ U z ∧ U z ≤ B • (1 : Herm n) ∧
      (∀ i, m^n / B^(n-1) ≤ hp.isHermitian.eigenvalues i ∧ hp.isHermitian.eigenvalues i ≤ B) ∧
      ‖dirichletCofactorOfMatrix (U z)‖ ≤ B^(n-1)/4 ∧
      ∀ v : E n, (m^n / (4*B)) * ‖v‖^2 ≤ ⟪dirichletCofactorOfMatrix (U z) v, v⟫ := by
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  filter_upwards [h.values, ae_restrict_of_ae_restrict_of_subset hi hfloor] with z hz hh
  obtain ⟨hs,ht,he,_⟩ := hz
  have hf : 0 ≤ f z := (Complex.nonneg_iff.mp hs.det_nonneg).1.trans_eq he
  have hd : m^n ≤ f z := (pow_le_pow_left₀ hm.le hh n).trans_eq
    (Real.rpow_inv_natCast_pow hf (NeZero.ne n))
  have hl := hd.trans_eq he.symm
  have hp := positive_of_det hs (pow_pos hm n) hl
  have hB := (KEBall.dirichlet_posDef_trace_re_pos hp).trans_le ht
  have hE := KEBall.eigenvalues_bounds_of_posDef_det_trace hp hB hl ht
  exact ⟨hp, he, hd, ht, Matrix.le_iff.mpr (trace_floor hs hl hB ht),
    upper_of_eigenvalues hp.isHermitian (fun i => (hE i).2), hE, cofactor_bounds hp hB ht hl⟩

end PDEWeak.Rough
