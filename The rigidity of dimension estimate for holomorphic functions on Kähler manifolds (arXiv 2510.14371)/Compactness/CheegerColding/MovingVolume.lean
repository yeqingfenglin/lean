import CheegerColding.LimitComparison

/-!
# Convergence of volumes for moving balls

A common comparison profile makes the errors from shrinking or
enlarging a positive radius tend to zero. Both open and closed moving
balls are allowed. The total measures need not be finite.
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
  {μ : Measure Y} {V : ℝ → ℝ} (H : MeasuredLimit L ν μ)
include H

theorem volume_tendsto_between (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V)
    (y : Y) (q : ∀ i, X i) (hq : Tendsto (fun i => dist (q i) (L.sample i y)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 r))
    (a : ℕ → ℝ) (ha : ∀ᶠ i in atTop, (ν i).real (ball (q i) (s i)) ≤ a i ∧
      a i ≤ (ν i).real (closedBall (q i) (s i))) :
    Tendsto a atTop (𝓝 (μ.real (ball y r))) := by
  let _ := H.regular
  have hb' := H.relative_comparison hc hp hb
  have hVr := hp r hr
  let b := μ.real (ball y r)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t : ℝ => b * V (r-t) / V r - t) (𝓝[>] 0) (𝓝 b) := by
    simpa [mul_div_cancel_right₀ _ hVr.ne'] using
      (((hc.continuousAt.tendsto.comp (ht.const_sub r)).const_mul b).div_const (V r)).sub ht
  have hu : Tendsto (fun t : ℝ => b * V (r+t) / V r + t) (𝓝[>] 0) (𝓝 b) := by
    simpa [mul_div_cancel_right₀ _ hVr.ne'] using
      (((hc.continuousAt.tendsto.comp (ht.const_add r)).const_mul b).div_const (V r)).add ht
  rw [tendsto_order]
  constructor
  · intro c hcb
    obtain ⟨t,ht₀,htr,htc⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((ht.eventually (gt_mem_nhds hr)).and (hl.eventually (lt_mem_nhds hcb)))).exists
    have h : b * V (r-t) / V r ≤ μ.real (closedBall y (r-t)) := by
      apply (div_le_iff₀ hVr).mpr
      exact (hb' y (sub_pos.mpr htr) (sub_le_self _ ht₀.le)).trans
        (mul_le_mul_of_nonneg_right (measureReal_mono ball_subset_closedBall
          (isCompact_closedBall _ _).measure_lt_top.ne) hVr.le)
    filter_upwards [ha,H.moving_volumes y q hq s hs ht₀] with i hi hi'
    exact htc.trans_le ((sub_le_sub h le_rfl).trans (hi'.1.trans hi.1))
  · intro c hbc
    obtain ⟨t,ht₀,htc⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (hu.eventually (gt_mem_nhds hbc))).exists
    have h : μ.real (ball y (r+t)) ≤ b * V (r+t) / V r :=
      (le_div_iff₀ hVr).mpr (hb' y hr (le_add_of_nonneg_right ht₀.le))
    filter_upwards [ha,H.moving_volumes y q hq s hs ht₀] with i hi hi'
    exact (hi.2.trans (hi'.2.trans (add_le_add h le_rfl))).trans_lt htc

theorem ball_volume_tendsto (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V)
    (y : Y) (q : ∀ i, X i) (hq : Tendsto (fun i => dist (q i) (L.sample i y)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun i => (ν i).real (ball (q i) (s i))) atTop (𝓝 (μ.real (ball y r))) ∧
    Tendsto (fun i => (ν i).real (closedBall (q i) (s i))) atTop (𝓝 (μ.real (ball y r))) := by
  have h (i : ℕ) := measureReal_mono (μ := ν i)
    (ball_subset_closedBall : ball (q i) (s i) ⊆ closedBall (q i) (s i))
    (isCompact_closedBall _ _).measure_lt_top.ne
  exact ⟨H.volume_tendsto_between hc hp hb y q hq hr s hs _ (Eventually.of_forall fun i =>
    ⟨le_rfl,h i⟩),H.volume_tendsto_between hc hp hb y q hq hr s hs _ (Eventually.of_forall fun i =>
    ⟨h i,le_rfl⟩)⟩

end CheegerColding.MeasuredLimit
