import CheegerColding.VolumeDensity
import CheegerColding.BallContinuity
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Differentiation at moving centers in Ricci limit spaces

Relative comparison gives uniform local doubling without a lower
bound on the volume. The moving-ball density theorem then supplies
nearby points in any fixed measurable set at almost every point of it.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {n : ℕ} {K : ℝ}

theorem model_volume_triple (hn : 1 ≤ n) (K : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      modelVolume n (K^2) (3*r) / modelVolume n (K^2) r ≤ 2*3^n := by
  have ht : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul 3))
      (Eventually.mono self_mem_nhdsWithin fun _ hr => mul_pos (by norm_num) hr)
  filter_upwards [self_mem_nhdsWithin,((tendsto_modelVolume_div_euclidean hn
    (sq_nonneg K)).comp ht).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with r hr hu
  have hr' : 0 < r := hr
  have hl := modelVolume_zero_le (n := n) (sq_nonneg K) hr'.le
  rw [modelVolume_zero_curvature hn] at hl
  have hpos := euclideanUnitBallVolume_pos n
  apply (div_le_iff₀ (modelVolume_pos hn (sq_nonneg K) hr')).mpr
  refine ((div_lt_iff₀ (by positivity : 0 < euclideanUnitBallVolume n * (3*r)^n)).mp hu).le.trans ?_
  rw [mul_pow]
  calc
    _ = 2*3^n * (euclideanUnitBallVolume n * r^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem RelativeVolumeComparison.local_doubling
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨(2*3^n : ℝ).toNNReal,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,model_volume_triple hn K] with r hr hu
  intro x
  have hr' : 0 < r := hr
  have hb := h.ball_bound (fun _ ht => modelVolume_pos hn (sq_nonneg K) ht) x hr'
    (show r ≤ 3*r by linarith)
  have hreal := hb.trans (mul_le_mul_of_nonneg_right hu measureReal_nonneg)
  have hle := ENNReal.ofReal_le_ofReal hreal
  rw [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,ENNReal.ofReal_mul (by positivity),
    Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] at hle
  refine (measure_mono (closedBall_subset_ball (by linarith : 2*r < 3*r))).trans (hle.trans ?_)
  exact mul_le_mul_right (measure_mono ball_subset_closedBall) _

variable [BorelSpace Y]

/-- A conull condition on a set allows bounded displacement of centers
at a prescribed vanishing scale. The assertion is uniform over sequences. -/
theorem ae_nearby_mem [IsUnifLocDoublingMeasure μ] {S : Set Y} (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ (w : ℕ → Y) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      ∀ C : ℝ, (∀ᶠ i in atTop, dist (w i) x ≤ C * δ i) →
        ∀ᶠ i in atTop, ∃ y ∈ S, dist y (w i) ≤ δ i := by
  apply (ae_restrict_iff' hS).mp
  have hall := ae_all_iff.mpr fun j : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S (j : ℝ)
  filter_upwards [hall] with x hx w δ hδ C hw
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have he : ∀ᶠ i in atTop, x ∈ closedBall (w i) (j * δ i) := by
    filter_upwards [hw,hδ.eventually self_mem_nhdsWithin] with i hi hi'
    rw [mem_closedBall,dist_comm]
    exact hi.trans (mul_le_mul_of_nonneg_right hj.le (mem_Ioi.mp hi').le)
  filter_upwards [(hx j w δ hδ he).eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hne : (S ∩ closedBall (w i) (δ i)).Nonempty := by
    by_contra! h
    simp [h] at hi
  obtain ⟨y,hy,hy'⟩ := hne
  exact ⟨y,hy,mem_closedBall.mp hy'⟩

end CheegerColding
