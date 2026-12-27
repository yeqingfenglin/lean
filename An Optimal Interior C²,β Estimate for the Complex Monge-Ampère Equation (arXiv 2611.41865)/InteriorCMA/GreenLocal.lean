import InteriorCMA.GreenRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local C² regularity of Green averages

A cutoff supported inside the given ball provides a global C¹ function.
The green averages agree near each point of the closed unit ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o x : E} {u v : E → ℝ} {α K t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem GradientBound.one (h : GradientBound u (ball o 2) α K) (ha : 0 < α) :
    ContDiffOn ℝ 1 u (ball o 2) := by
  rw [← zero_add (1:ℕ∞ω),contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun z hz => (h.diff z hz).differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  intro x hx
  have hc : Continuous (fun y => K * dist y x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr ha.le))
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun y => K * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [isOpen_ball.eventually_mem hx] with y hy
  exact h.holder _ hx _ hy

omit [MeasurableSpace E] [BorelSpace E] in
theorem local_extension (h : ContDiffOn ℝ 1 u (ball o 2)) :
    ∃ v : E → ℝ, ContDiff ℝ 1 v ∧ EqOn u v (closedBall o (7/4)) := by
  let φ : ContDiffBump o := ⟨7/4,15/8,by norm_num,by norm_num⟩
  refine ⟨fun y => φ y * u y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ ball o 2
    · exact φ.contDiff.contDiffAt.mul (h.contDiffAt (isOpen_ball.mem_nhds hx))
    have hx' : φ.rOut < dist x o := by
      change (15:ℝ)/8 < dist x o
      rw [mem_ball, not_lt] at hx
      linarith
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto x).eventually
      (lt_mem_nhds hx')] with y hy
    change φ.rOut < dist y o at hy
    rw [φ.zero_of_le_dist (le_of_lt hy),zero_mul]
  · intro y hy
    dsimp only
    rw [φ.one_of_mem_closedBall hy,one_mul]

theorem green_congr_local (h : EqOn u v (closedBall o (7/4)))
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    green u t =ᶠ[𝓝 x] green v t := by
  have hi : x ∈ ball o (5/4) := closedBall_subset_ball (by norm_num : (1:ℝ) < 5/4) hx
  filter_upwards [isOpen_ball.eventually_mem hi] with z hz
  unfold green
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.le] at hs
  dsimp only [ballMean]
  rw [setAverage_eq,setAverage_eq]
  congr 2
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y hy
  apply h
  apply mem_closedBall.mpr
  have he : dist (z+s • y) z ≤ s := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_right hs.1 (by simpa using hy)
  linarith [dist_triangle (z+s • y) z o,mem_ball.mp hz,hs.2]

theorem green_smooth_local (h : ContDiffOn ℝ 1 u (ball o 2))
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    ContDiffAt ℝ 2 (green u t) x := by
  obtain ⟨v,hv,he⟩ := local_extension h
  exact (Regularity.green_two hv ht).contDiffAt.congr_of_eventuallyEq
    (green_congr_local he ht ht1 hx)

theorem GradientBound.green_smooth (h : GradientBound u (ball o 2) α K) (ha : 0 < α)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    ContDiffAt ℝ 2 (green u t) x :=
  green_smooth_local (h.one ha) ht ht1 hx

end InteriorCMA
