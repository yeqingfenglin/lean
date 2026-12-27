import PDEWeak.MixedCoordinates
import KEBall.DirichletRankOneRecovery
import KEBall.CofactorDivergence
import KEBall.DirichletLinearizedEnergy

/-!
# Quadratic error in the frozen determinant equation

On real bilinear forms the real part of the complex determinant is smooth.
The derivative is the mixed trace with the adjugate. On a bounded set the
second derivative is bounded, giving a quadratic Taylor error.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Metric Set InteriorCMA
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.Endpoint

variable {n : ℕ}

def complexProjection (n : ℕ) : Bilinear n →L[ℝ] Herm n :=
  LinearMap.toContinuousLinearMap {
    toFun := complexPart
    map_add' := by
      intro H K
      ext i j : 1
      simp only [complexPart, _root_.add_apply,Matrix.add_apply,
        Complex.ofReal_add,Complex.ofReal_sub]
      ring
    map_smul' := by
      intro a H
      ext i j : 1
      simp only [complexPart, _root_.smul_apply,Matrix.smul_apply,
        Complex.real_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,RingHom.id_apply]
      ring }

theorem continuous_complex_part (n : ℕ) : Continuous (@complexPart n) :=
  (complexProjection n).continuous

def density (H : Bilinear n) : ℝ := (complexPart H).det.re

theorem density_smooth (n : ℕ) : ContDiff ℝ 2 (@density n) := by
  have h : ContDiff ℝ 2 (fun A : Herm n => A.det.re) := by
    rw [← contDiffOn_univ]
    apply Complex.reCLM.contDiff.comp_contDiffOn
    exact KEBall.contDiffOn_det_of_contDiffOn_entries (A := id) fun i j =>
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := Herm n)) i) j).contDiffOn
  have hc : ContDiff ℝ 2 (complexProjection n) := by exact ContinuousLinearMap.contDiff _
  exact h.comp hc

theorem density_deriv (H B : Bilinear n) :
    fderiv ℝ density H B = ((complexPart H).adjugate * complexPart B).trace.re := by
  let P := complexProjection n
  have hP : HasFDerivAt P P H := by exact ContinuousLinearMap.hasFDerivAt _
  have h := (Complex.reCLM.hasFDerivAt.comp (P H)
    (KEBall.complex_det_differentiableAt (P H)).hasFDerivAt).comp H hP
  rw [show (@density n) = (Complex.reCLM ∘ Matrix.det) ∘ P from rfl,
    h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    KEBallProbe.fderiv_real_complex_det]
  rfl

theorem smooth_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : E → ℝ} (h : ContDiff ℝ 2 ρ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ H K : E, ‖H‖ ≤ M → ‖K‖ ≤ M →
      |ρ K - ρ H - fderiv ℝ ρ H (K-H)| ≤ C * ‖K-H‖^2 := by
  have hd := h.fderiv_right (m := 1) (by norm_num)
  let B := closedBall (0 : E) M
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
    (hd.continuous_fderiv one_ne_zero).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hM))
  refine ⟨C+1, by positivity, ?_⟩
  intro H K hH hK
  have hH' : H ∈ B := by simpa [B,mem_closedBall] using hH
  have hK' : K ∈ B := by simpa [B,mem_closedBall] using hK
  have hh : H ∈ B ∩ closedBall H ‖K-H‖ := ⟨hH', mem_closedBall_self (norm_nonneg _)⟩
  have hk : K ∈ B ∩ closedBall H ‖K-H‖ := ⟨hK', by rw [mem_closedBall, dist_eq_norm]⟩
  have hg (Y : E) (hy : Y ∈ B ∩ closedBall H ‖K-H‖) :
      ‖fderiv ℝ ρ Y - fderiv ℝ ρ H‖ ≤ C * ‖K-H‖ := by
    have h' := (convex_closedBall (0:E) M).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable one_ne_zero z) hC hH' hy.1
    exact h'.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact hy.2) hC0)
  have he := ((convex_closedBall (0:E) M).inter
      (convex_closedBall H ‖K-H‖)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => h.differentiable (by norm_num) z) hg hh hk
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem adjugate_pos {A : Herm n} (hA : A.PosDef) : A.adjugate.PosDef := by
  have he : A.det = (A.det.re : ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [KEBall.adjugate_eq_det_smul_inv hA, he]
  exact hA.inv.smul (Complex.zero_lt_real.mpr (Complex.pos_iff.mp hA.det_pos).1)

end PDEWeak.Endpoint
