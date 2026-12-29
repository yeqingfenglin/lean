import CheegerColding.MeasuredLimit

/-!
# Ball estimates for pointed measured limits

Open and closed balls are separated by a radial margin. No boundary
nullity is assumed here. The margin absorbs the error of the return map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.MeasuredLimit

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p}
  [ProperSpace Y] [∀ i, ProperSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]
  {μ : Measure Y} (H : MeasuredLimit L ν μ)
include H

theorem lower_volume (y : Y) {r R ε : ℝ} (hr : r < R) (he : 0 < ε) :
    ∀ᶠ i in atTop, μ.real (closedBall y r) - ε ≤ (ν i).real (ball (L.sample i y) R) := by
  let _ := H.regular
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  have h := H.vague.eventually_real_le_open (U := ball y s) isOpen_ball measure_ball_lt_top.ne he
    (Eventually.of_forall fun _ => measure_ball_lt_top.ne)
  filter_upwards [h,H.inverse.push_le_ball ν y hs'] with i hi hi'
  have hl := measureReal_mono (μ := μ) (closedBall_subset_ball hs : closedBall y r ⊆ ball y s)
    measure_ball_lt_top.ne
  have hu := (measure_mono (μ := H.inverse.push ν i) ball_subset_closedBall).trans hi'
  exact (sub_le_sub hl (le_refl ε)).trans
    (hi.trans (ENNReal.toReal_mono measure_ball_lt_top.ne hu))

theorem upper_volume (y : Y) {r R ε : ℝ} (hr : r < R) (he : 0 < ε) :
    ∀ᶠ i in atTop, (ν i).real (closedBall (L.sample i y) r) ≤ μ.real (ball y R) + ε := by
  let _ := H.regular
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  have h := H.vague.eventually_real_compact_le (isCompact_closedBall y s) he
  filter_upwards [h,H.inverse.ball_le_push ν y hs] with i hi hi'
  have hu := measureReal_mono (μ := μ) (closedBall_subset_ball hs' : closedBall y s ⊆ ball y R)
    measure_ball_lt_top.ne
  have hl := hi'.trans (measure_mono ball_subset_closedBall)
  exact (ENNReal.toReal_mono (measure_lt_top _ _).ne hl).trans
    (hi.trans (by linarith only [hu]))

/-- If a sample moves by a vanishing distance and the radii converge,
the same one-sided inequalities hold with an arbitrarily small margin. -/
theorem moving_volumes (y : Y) (q : ∀ i, X i) (hq : Tendsto (fun i => dist (q i)
      (L.sample i y)) atTop (𝓝 0)) {r : ℝ} (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 r))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, μ.real (closedBall y (r-ε)) - ε ≤ (ν i).real (ball (q i) (s i)) ∧
      (ν i).real (closedBall (q i) (s i)) ≤ μ.real (ball y (r+ε)) + ε := by
  filter_upwards [H.lower_volume y (show r-ε < r-ε/2 by linarith) he,
    H.upper_volume y (show r+ε/2 < r+ε by linarith) he,
    hq.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    hs.eventually (Ioo_mem_nhds (show r-ε/4 < r by linarith) (show r < r+ε/4 by linarith))]
    with i hl hu hi hsi
  constructor
  · apply hl.trans
    refine measureReal_mono ?_ measure_ball_lt_top.ne
    intro x hx
    apply mem_ball.mpr
    linarith only [mem_ball.mp hx, hi,hsi.1,
      dist_triangle x (L.sample i y) (q i),dist_comm (q i) (L.sample i y)]
  · apply le_trans _ hu
    refine measureReal_mono ?_ (isCompact_closedBall _ _).measure_lt_top.ne
    intro x hx
    apply mem_closedBall.mpr
    linarith only [mem_closedBall.mp hx,hi,hsi.2,dist_triangle x (q i) (L.sample i y)]

end CheegerColding.MeasuredLimit
