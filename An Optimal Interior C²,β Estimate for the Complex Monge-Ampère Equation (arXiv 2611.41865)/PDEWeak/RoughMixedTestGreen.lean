import PDEWeak.RoughMixedDual
import InteriorCMA.ClassicalMixed

/-!
# Green averages as tests for the mixed inequality

At fixed radius the averaging operator preserves smoothness and
nonnegativity. Its support grows by at most the radius, and a constant
mixed trace commutes with the average.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

open Metric Set InteriorCMA InteriorCMA.Regularity
open scoped ContDiff ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed
variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem smooth_average {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → F} (hu : ContDiff ℝ ∞ u) (t : ℝ) : ContDiff ℝ ∞ (G u t) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero => simpa using continuous_G hu.continuous t
  | succ k ih =>
    obtain ⟨hd,hc⟩ := contDiff_infty_iff_fderiv.mp hu
    have he (z : X) := G_deriv hd hc.continuous t z
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (he z).differentiableAt, by simp, ?_⟩
    rw [funext fun z => (he z).fderiv]
    exact ih hc

theorem green_support {φ : X → ℝ} {o : X} {r t : ℝ}
    (hs : tsupport φ ⊆ ball o r) (ht : 0 < t) :
    tsupport (green φ t) ⊆ closedBall o (t+r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have he : EqOn φ (fun _ => 0) (closedBall x t) := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hn
    rw [mem_closedBall,dist_comm] at hy
    exact mem_closedBall.mpr ((dist_triangle x y o).trans (add_le_add hy (mem_ball.mp (hs h)).le))
  apply hx
  rw [LLZPrepare.green_eq ht he]
  simp [green,ballMean]

/-- A nonnegative smooth test for the distributional mixed trace remains
admissible after averaging whenever the enlarged support is interior. -/
theorem green_test [NeZero n] {o : X} {r t : ℝ} {φ : X → ℝ} {M : Herm n}
    (_hM : M.PosDef) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o r)
    (hnn : ∀ z, 0 ≤ φ z) (ht : 0 < t) :
    ContDiff ℝ ∞ (green φ t) ∧ tsupport (green φ t) ⊆ closedBall o (t+r) ∧
      (∀ z, 0 ≤ green φ t z) ∧
      (∀ z, (M * complexHessian (green φ t) z).trace.re =
        green (fun y => (M * complexHessian φ y).trace.re) t z) := by
  refine ⟨?_,green_support hs ht,
    fun z => LLZPrepare.lower hφ.continuous ht (fun y _ => hnn y),
    mixed_commutes M (contDiff_infty.mp hφ 2) ht⟩
  rw [← G_real hφ.continuous ht.le]
  exact smooth_average hφ t

end PDEWeak.RoughMixed
