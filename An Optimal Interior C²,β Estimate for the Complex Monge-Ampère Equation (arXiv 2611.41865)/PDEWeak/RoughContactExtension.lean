import PDEWeak.RoughContactInterior
import PDEWeak.InteriorExtensions
import PDEWeak.LLZPrepareGreen

/-!
# Local potentials and open-ball suprema

Only the potential is extended across the outer sphere. The density
and its distributional lower bound stay on the original ball.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n

theorem mass_of_mean (h : (⨍ z in ball o 2, g z) ≤ M) :
    (∫ z in ball o 2, g z) ≤ volume.real (ball (0:X) 2) * M := by
  have hv : 0 < volume.real (ball o 2) := ENNReal.toReal_pos
    (measure_ball_pos volume o (by norm_num : (0:ℝ) < 2)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv,
    Measure.addHaar_real_ball_center volume o 2] at h
  exact h

theorem extend (hα : 0 < α) (grad : GradientBound u (ball o 2) α K) :
    ∃ v : X → ℝ, Continuous v ∧ EqOn u v (ball o 2) := by
  apply potential_extension hα (zero_lt_one.trans_le (le_max_left 1 K))
  refine ⟨grad.diff,?_⟩
  intro x hx y hy
  exact (grad.holder x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem error_eq {v : X → ℝ} (he : EqOn u v (ball o 2))
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    EqOn (error u (green u) t) (error v (green v) t) (closedBall o 1) := by
  intro z hz
  have hi := interior_inclusion hz ht'
  unfold error
  rw [LLZPrepare.green_eq ht (he.mono hi), he (hi (mem_closedBall_self ht.le))]

theorem le_open_sup {Q : X → ℝ} (hr : 0 < r)
    (hc : ContinuousOn Q (closedBall p r)) :
    ∀ z ∈ closedBall p r, Q z ≤ sSup (Q '' ball p r) := by
  have hb : BddAbove (Q '' ball p r) :=
    ((isCompact_closedBall p r).bddAbove_image hc).mono (image_mono ball_subset_closedBall)
  have hu : ∀ z ∈ ball p r, Q z ≤ sSup (Q '' ball p r) :=
    fun z hz => le_csSup hb (mem_image_of_mem Q hz)
  intro z hz
  have hcl : z ∈ closure (ball p r) := by rwa [closure_ball p hr.ne']
  exact ContinuousWithinAt.closure_le hcl ((hc z hz).mono ball_subset_closedBall)
    continuousWithinAt_const hu

end PDEWeak.RoughContact
