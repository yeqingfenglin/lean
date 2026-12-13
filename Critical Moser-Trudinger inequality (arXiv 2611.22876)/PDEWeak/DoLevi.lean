import PDEWeak.Parabolic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Translation and the Hessian of the square of a potential

The real Riesz representative of the derivative gives the positive term
in the complex Hessian of the square. In the coordinate convention used
here this term is half the outer product of the conjugated gradient with
the gradient. Its trace controls every real directional derivative.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000

open Filter PshLines InnerProductSpace
open scoped Topology ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

variable {n : ℕ} {u : ComplexModel n → ℝ} {x : ComplexModel n}

/-- Spatial translation commutes with the coordinate complex Hessian. -/
theorem do_shift_hessian (z : ComplexModel n) (_hu : ContDiffAt ℝ 2 u (x+z)) :
    complexHessian (fun y => u (y+z)) x = complexHessian u (x+z) := by
  ext i j : 1
  simp only [complexHessian, realHessian, iteratedFDeriv_comp_add_right]

private theorem real_hessian_square (hu : ContDiffAt ℝ 2 u x) (v w : ComplexModel n) :
    realHessian (fun y => (u y)^2) x v w =
      2 * u x * realHessian u x v w + 2 * fderiv ℝ u x v * fderiv ℝ u x w := by
  have h₁ := hu.differentiableAt (by norm_num)
  have h₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : fderiv ℝ (fun y => (u y)^2) =ᶠ[𝓝 x] fun y => (2 * u y) • fderiv ℝ u y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    rw [fderiv_fun_pow 2 (hy.differentiableAt (by norm_num))]
    norm_num [two_smul, two_mul]
  rw [realHessian_eq_fderiv, realHessian_eq_fderiv, hd.fderiv_eq,
    fderiv_fun_smul (h₁.const_mul 2) h₂, fderiv_const_mul h₁]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- The trace identity fixes the constant in the directional derivative bound. -/
private theorem trace_gradient (g : ComplexModel n) :
    2 * ((1/2 : ℝ) • Matrix.vecMulVec (star (WithLp.ofLp g)) (WithLp.ofLp g)).trace.re =
      ‖g‖^2 := by
  have he : (inner ℂ g g).re = ‖g‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
  rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, Complex.smul_re, smul_eq_mul, he]
  ring

/-- The rank-one positive contribution in the square of a potential, with
the factor two corresponding to the quarter-Laplacian normalization. -/
theorem do_square_levi (hu : ContDiffAt ℝ 2 u x) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧
      (∀ v : ComplexModel n, (fderiv ℝ u x v)^2 ≤ 2 * B.trace.re * ‖v‖^2) ∧
      complexHessian (fun y => (u y)^2) x = (2 * u x) • complexHessian u x + B := by
  let g := (toDual ℝ (ComplexModel n)).symm (fderiv ℝ u x)
  have hD (v : ComplexModel n) : fderiv ℝ u x v = inner ℝ g v := toDual_symm_apply.symm
  refine ⟨(1/2 : ℝ) • Matrix.vecMulVec (star (WithLp.ofLp g)) (WithLp.ofLp g),
    (Matrix.posSemidef_vecMulVec_star_self _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_, ?_⟩
  · intro v
    rw [trace_gradient, hD, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g v) 2
  · have hR (i : Fin n) : fderiv ℝ u x (coordinateVector i) = (g i).re := by
      rw [hD]
      simp [PiLp.inner_apply, coordinateVector, PiLp.single_apply, apply_ite]
    have hI (i : Fin n) : fderiv ℝ u x (Complex.I • coordinateVector i) = (g i).im := by
      rw [hD]
      simp [PiLp.inner_apply, coordinateVector, PiLp.single_apply, apply_ite]
    ext i j : 1
    apply Complex.ext <;>
      simp [complexHessian, real_hessian_square hu, hR, hI, Matrix.vecMulVec_apply,
        Complex.mul_re, Complex.mul_im] <;> ring

end PDEWeak
