import CheegerColding.LocalDoubling

/-!
# Density under bounded displacement at vanishing scales

For a fixed positive radius, relative comparison gives continuity in
the center. The lower estimate at small scales then holds at every
point. For the upper estimate we use differentiation on the countable
family of rational sublevel sets.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {n : ℕ} {K θ : ℝ} {x : Y}

theorem model_volume_dilation (hn : 1 ≤ n) (K : ℝ)
    {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => modelVolume n (K^2) (R*ρ i) / modelVolume n (K^2) (ρ i))
      atTop (𝓝 (R^n)) := by
  have h (a : ℝ) (ha : 0 < a) :
      Tendsto (fun i => modelVolume n (K^2) (a*ρ i) / ρ i^n) atTop
        (𝓝 (euclideanUnitBallVolume n * a^n)) := by
    have hv := ratio_blowup_volume hr ht (a := fun _ => modelVolume n (K^2)) (K := K)
      (θ := 1) hn ha (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (div_self (modelVolume_pos hn (sq_nonneg K) (mul_pos ha (hr i))).ne').symm))
    rwa [one_mul] at hv
  have h₁ := h 1 zero_lt_one
  simp only [one_pow,mul_one,one_mul] at h₁
  have he := euclideanUnitBallVolume_pos n
  have hh := (h R hR).div h₁ he.ne'
  rw [mul_div_cancel_left₀ _ he.ne'] at hh
  exact hh.congr' (Eventually.of_forall fun i => div_div_div_cancel_right₀ (pow_pos (hr i) n).ne' _ _)

/-- Every ball with positive radius has ratio at most the threshold. -/
def densitySublevel (n : ℕ) (K : ℝ) (μ : Measure Y) (c : ℝ) : Set Y :=
  {x | ∀ s : ℝ, 0 < s → volumeRatio n K μ x s ≤ c}

/-- Stability of density under all shifts of order at most the radius. -/
def HasMovingDensity (n : ℕ) (K : ℝ) (μ : Measure Y) (x : Y) (θ : ℝ) : Prop :=
  ∀ (w : ℕ → Y) (ρ : ℕ → ℝ), (∀ i, 0 < ρ i) → Tendsto ρ atTop (𝓝 0) →
    ∀ C : ℝ, (∀ᶠ i in atTop, dist (w i) x ≤ C * ρ i) →
      Tendsto (fun i => volumeRatio n K μ (w i) (ρ i)) atTop (𝓝 θ)

variable [ProperSpace Y] [IsFiniteMeasureOnCompacts μ]

theorem RelativeVolumeComparison.closed_sublevel
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n) (c : ℝ) :
    IsClosed (densitySublevel n K μ c) := by
  unfold densitySublevel
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun hs =>
    isClosed_le ((h.continuous_center (continuous_modelVolume _ _)
      (fun _ ht => modelVolume_pos hn (sq_nonneg K) ht) hs).div_const _) continuous_const

theorem RelativeVolumeComparison.ratio_lower
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (hx : Tendsto (volumeRatio n K μ x) (𝓝[>] 0) (𝓝 θ))
    {w : ℕ → Y} {ρ : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 x))
    (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0)) {a : ℝ} (ha : a < θ) :
    ∀ᶠ i in atTop, a < volumeRatio n K μ (w i) (ρ i) := by
  obtain ⟨s,hs,hsa⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hx.eventually (lt_mem_nhds ha))).exists
  have hc : Continuous (fun y => volumeRatio n K μ y s) :=
    (h.continuous_center (continuous_modelVolume _ _)
      (fun _ hu => modelVolume_pos hn (sq_nonneg K) hu) hs).div_const _
  filter_upwards [(hc.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hsa),
    ht.eventually (gt_mem_nhds hs)] with i hi hi'
  exact hi.trans_le ((h.antitone_ratio hn _) (hr i) hs hi'.le)

end CheegerColding
