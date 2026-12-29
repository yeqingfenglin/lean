import CheegerColding.MeasuredBalls

/-!
# Stability of relative volume comparison

Compare a slightly larger ball with a slightly smaller one before
passing to the limit. The resulting inequality has a closed outer ball
and an open inner ball, including equal radii. In particular every
positive-radius sphere has measure zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

/-- The inequality is homogeneous in the measure and makes sense even
when the support has yet to be identified. -/
def RelativeVolumeComparison {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (V : ℝ → ℝ) : Prop :=
  ∀ x : Y, ∀ {r R : ℝ}, 0 < r → r ≤ R →
    μ.real (ball x R)*V r ≤ μ.real (ball x r)*V R

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {V : ℝ → ℝ} {μ : Measure Y}

theorem RelativeVolumeComparison.smul (h : RelativeVolumeComparison μ V) (c : ℝ≥0∞) :
    RelativeVolumeComparison (c • μ) V := by
  intro x r R hr hrR
  simp only [Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hr hrR) ENNReal.toReal_nonneg

theorem RelativeVolumeComparison.ball_bound (h : RelativeVolumeComparison μ V)
    (hV : ∀ s, 0 < s → 0 < V s) (x : Y) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ.real (ball x R) ≤ (V R / V r) * μ.real (ball x r) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (hV r hr),mul_comm (V R)]
  exact h x hr hrR

section
variable [BorelSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {p : ∀ i, X i} {L : PointedLimit o X p}
    [ProperSpace Y] [∀ i, ProperSpace (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (H : MeasuredLimit L ν μ)
include H

theorem MeasuredLimit.closed_comparison (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V)
    (y : Y) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ.real (closedBall y R)*V r ≤ μ.real (ball y r)*V R := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun t : ℝ => (μ.real (closedBall y R)-t)*V (r-t))
      (𝓝[>] 0) (𝓝 (μ.real (closedBall y R)*V r)) := by
    simpa using (ht.const_sub (μ.real (closedBall y R))).mul
      (hc.continuousAt.tendsto.comp (ht.const_sub r))
  have h₂ : Tendsto (fun t : ℝ => (μ.real (ball y r)+t)*V (R+t))
      (𝓝[>] 0) (𝓝 (μ.real (ball y r)*V R)) := by
    simpa using (ht.const_add (μ.real (ball y r))).mul
      (hc.continuousAt.tendsto.comp (ht.const_add R))
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hr)] with t ht₀ htr
  have he : 0 < t := ht₀
  have hrt : 0 < r-t := sub_pos.mpr htr
  have hRt : r-t ≤ R+t := by linarith
  obtain ⟨i,hi,hl,hu⟩ := (hb.and ((H.lower_volume y (lt_add_of_pos_right R he) he).and
    (H.upper_volume y (sub_lt_self r he) he))).exists
  have hu' := (measureReal_mono ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top.ne).trans hu
  exact (mul_le_mul_of_nonneg_right hl (hp _ hrt).le).trans
    ((hi _ hrt hRt).trans (mul_le_mul_of_nonneg_right hu' (hp _ (hrt.trans_le hRt)).le))

theorem MeasuredLimit.relative_comparison (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V) :
    RelativeVolumeComparison μ V := by
  let _ := H.regular
  intro y r R hr hrR
  apply le_trans _ (H.closed_comparison hc hp hb y hr hrR)
  exact mul_le_mul_of_nonneg_right
    (measureReal_mono ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top.ne)
    (hp _ hr).le

theorem MeasuredLimit.closedBall_eq (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V) (y : Y) {r : ℝ} (hr : 0 < r) :
    μ (closedBall y r) = μ (ball y r) := by
  let _ := H.regular
  have hu := le_of_mul_le_mul_right (H.closed_comparison hc hp hb y hr le_rfl) (hp _ hr)
  exact le_antisymm ((ENNReal.toReal_le_toReal (isCompact_closedBall _ _).measure_lt_top.ne
    measure_ball_lt_top.ne).mp hu) (measure_mono ball_subset_closedBall)

theorem MeasuredLimit.sphere_null (hc : Continuous V) (hp : ∀ s, 0 < s → 0 < V s)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V) (y : Y) {r : ℝ} (hr : 0 < r) :
    μ (sphere y r) = 0 := by
  let _ := H.regular
  rw [← closedBall_sdiff_ball,measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne,H.closedBall_eq hc hp hb y hr,tsub_self]

end
end CheegerColding
