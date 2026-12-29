import CheegerColding.BallContinuity
import CheegerColding.PointedDiagonal

/-!
# Uniform convergence on compact families of balls

The return maps for measured convergence need no compatibility under
recentering. Compactness and moving-center convergence suffice.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p}
  {ν : ∀ i, Measure (X i)} {μ : Measure Y} {V : ℝ → ℝ}

def MeasuredLimit.subseq (H : MeasuredLimit L ν μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MeasuredLimit (L.subseq hφ) (fun i => ν (φ i)) μ where
  inverse := H.inverse.subseq hφ
  regular := H.regular
  vague f := (H.vague f).comp hφ.tendsto_atTop

omit [MeasurableSpace Y] [BorelSpace Y] [∀ i, MeasurableSpace (X i)] in
theorem PointedLimit.moving_sample (L : PointedLimit o X p) {y : Y} {z : ℕ → Y}
    (ht : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun i => dist (L.sample i (z i)) (L.sample i y)) atTop (𝓝 0) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(L.recenter y).distortion ε hε (ε/2) (half_pos hε),
    hd.eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
  have he := hi (z i) (mem_closedBall.mpr (by linarith)) y (mem_closedBall_self hε.le)
  change |dist (L.sample i (z i)) (L.sample i y) - dist (z i) y| ≤ ε/2 at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  linarith only [(abs_le.mp he).2,hi']

variable [ProperSpace Y] [∀ i, ProperSpace (X i)] [∀ i, IsFiniteMeasureOnCompacts (ν i)]

theorem MeasuredLimit.uniform_balls (H : MeasuredLimit L ν μ)
    (hc : Continuous V) (hp : ∀ t, 0 < t → 0 < V t)
    (hb : ∀ᶠ i in atTop, RelativeVolumeComparison (ν i) V) (z : Y)
    (R : ℝ) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ closedBall z R, ∀ r ∈ Icc a b,
      dist ((ν i).real (ball (L.sample i y) r)) (μ.real (ball y r)) < ε := by
  let _ := H.regular
  by_contra h
  replace h := not_eventually.mp h
  obtain ⟨u,hu,hbad⟩ := extraction_of_frequently_atTop h
  push Not at hbad
  choose y hy r hr hfail using hbad
  obtain ⟨⟨w,s⟩,⟨_,hs⟩,ψ,hψ,ht⟩ :=
    ((isCompact_closedBall z R).prod (isCompact_Icc (a := a) (b := b))).tendsto_subseq
      (x := fun i => (y i,r i)) (fun i => ⟨hy i,hr i⟩)
  have hw : Tendsto (y ∘ ψ) atTop (𝓝 w) := continuous_fst.continuousAt.tendsto.comp ht
  have ht' : Tendsto (r ∘ ψ) atTop (𝓝 s) := continuous_snd.continuousAt.tendsto.comp ht
  have hs' := ha.trans_le hs.1
  have hμ := (H.relative_comparison hc hp hb).moving_ball hc hp hs' hw ht'
  have hφ := hu.comp hψ
  have hν := ((H.subseq hφ).ball_volume_tendsto hc hp (hφ.tendsto_atTop.eventually hb) w
    (fun i => L.sample (u (ψ i)) (y (ψ i))) ((L.subseq hφ).moving_sample hw) hs' _ ht').1
  have hh := (hν.dist hμ)
  rw [dist_self] at hh
  exact (not_le.mpr hε) (ge_of_tendsto hh (Eventually.of_forall fun i => hfail (ψ i)))

end CheegerColding
