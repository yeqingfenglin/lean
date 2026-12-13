import Compact
import RayEstimate

/-! # The logarithmic estimate for a radial limit of smooth tests

Only the approximants have a Dirichlet energy bound. Uniform convergence
on the closed disc makes their angular oscillation tend to zero.
-/

set_option autoImplicit false
open KEBall Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace PaperAudit

theorem limit_radial {w : DiscMap} {L B : ℝ} (hw : w ∈ limits L B)
    (hr : ∀ x y : E 1, ‖x‖ = ‖y‖ → w x = w y) :
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) ≤
      Real.exp (1+B/(16*Real.pi)) := by
  let F (ε : ℝ) := Real.exp (1 + B / (16 * Real.pi) + 2*ε) * Real.exp ε
  have hF : Continuous F := by unfold F; fun_prop
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (Real.exp (1 + B / (16 * Real.pi)))) := by
    have h0 : F 0 = Real.exp (1 + B / (16 * Real.pi)) := by simp [F]
    rw [← h0]
    exact hF.continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  obtain ⟨v,hv,hclose⟩ := ((mem_closure_iff_frequently.mp
    (show w ∈ closure (tests L B) from hw)).and_eventually (approx_on_disc hp)).exists
  have htest : GoodTest L B v := hv
  have hosc (x : E 1) (hx : x ∈ closedUnitBall 1) (y : E 1)
      (hy : y ∈ closedUnitBall 1) (he : ‖x‖ = ‖y‖) : v x ≤ v y + 2*ε := by
    linarith only [(abs_lt.mp (hclose x hx)).1, (abs_lt.mp (hclose y hy)).2, hr x y he]
  have hi (f : DiscMap) :
      IntegrableOn (fun x => Real.exp (f x)) (unitBall 1) (volume0 1) :=
    f.continuous.rexp.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall
      (by rw [volume0_unitBall 1 (by decide)]; exact ENNReal.one_ne_top)
  calc
    _ ≤ ∫ x in unitBall 1, Real.exp (v x) * Real.exp ε ∂volume0 1 := by
      apply setIntegral_mono_on (hi w) ((hi v).mul_const _) measurableSet_ball
      intro x hx
      change Real.exp (w x) ≤ Real.exp (v x) * Real.exp ε
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith only [(abs_lt.mp (hclose x (ball_subset_closedBall hx))).2])
    _ ≤ F ε := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right
        (near_radial htest (by positivity : 0 < 2*ε) hosc) (Real.exp_pos _).le

end PaperAudit

#print axioms PaperAudit.limit_radial
