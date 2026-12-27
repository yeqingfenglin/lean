import PDEWeak.LLZEnergy
import KEBall.BedfordTaylorCoordinates
import KEBall.GradientBridge

/-!
# Gradient of the trace from the trace energy

The Kähler symmetry rewrites each Wirtinger derivative of the trace as
a contraction of the third derivatives. Applying weighted Cauchy and the
positive trace ratio to a rank-one matrix removes the inverse metric.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Metric
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise
noncomputable section
namespace PDEWeak.Calabi
variable {n : ℕ} {u : E n → ℝ} {x : E n}

private theorem coord_bound [NeZero n] {G : Mat n} (hp : G.PosDef)
    (w : Fin n → ℂ) (i : Fin n) :
    ‖w i‖^2 ≤ (star w ⬝ᵥ (G⁻¹ *ᵥ w)).re * G.trace.re := by
  have h := dirichlet_posSemidef_trace_ratio_le hp (posSemidef_vecMulVec_self_star w)
  rw [Matrix.trace_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm (G⁻¹ *ᵥ w), div_le_iff₀ (dirichlet_posDef_trace_re_pos hp)] at h
  refine le_trans ?_ h
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)

theorem partial_trace_sq [NeZero n] (hu : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    (i : Fin n) :
    ‖partialZ i (fun y => (trG u y : ℂ)) x‖^2 ≤ (trG u x)^2 * Q u x := by
  let B : Tensor n := fun k => Z k (complexHessian u) x
  let w := fun j => partialZ j (fun y => (trG u y : ℂ)) x
  have hw : w = (fun j => ∑ k, B k j k) := by
    have he : (fun y => (trG u y : ℂ)) = (fun y => (complexHessian u y).trace) :=
      funext fun y => complexHessian_trace_real_cast hu.contDiffAt
    funext j
    dsimp only [w]
    rw [he]
    exact partialZ_trace_complexHessian hu.contDiffAt j
  have h := dirichlet_weighted_trace_cauchy hp B
  dsimp only at h
  rw [← hw] at h
  refine (coord_bound hp w i).trans
    ((mul_le_mul_of_nonneg_right h (dirichlet_posDef_trace_re_pos hp).le).trans_eq ?_)
  change (trG u x * Q u x) * trG u x = _
  ring

theorem gradient_trace [NeZero n] (hu : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef)
    {C M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (ht : trG u x ≤ M) (hq : Q u x ≤ C*M^4) :
    ‖fderiv ℝ (trG u) x‖ ≤ (2*n*C)*M^3 := by
  have hC' := one_pos.trans_le hC
  have hM' := one_pos.trans_le hM
  have hw (i : Fin n) : ‖partialZ i (fun y => (trG u y : ℂ)) x‖ ≤ C*M^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (trG u x)^2 * Q u x := partial_trace_sq hu hp i
      _ ≤ (trG u x)^2 * (C*M^4) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ ≤ M^2 * (C*M^4) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (dirichlet_posDef_trace_re_pos hp).le ht 2) (by positivity)
      _ = C*M^6 := by ring
      _ ≤ C^2*M^6 := mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide : (2:ℕ) ≠ 0))
        (by positivity)
      _ = (C*M^3)^2 := by ring
  have hd : DifferentiableAt ℝ (trG u) x :=
    (contDiff_complexHessian_trace_real hu).differentiable (by simp) x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_eq_wirtinger hd,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hcoord (i : Fin n) : ‖complexCoord v i‖ ≤ ‖v‖ := by
    rw [← complexCoordinates_apply]
    exact (PiLp.norm_apply_le _ _).trans_eq ((complexCoordinates n).norm_map v)
  calc
    _ ≤ 2 * ∑ _i : Fin n, (C*M^3)*‖v‖ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hw i) (hcoord i) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end PDEWeak.Calabi
