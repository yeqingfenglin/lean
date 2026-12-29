import CheegerColding.MovingDensity

/-!
# Typical power growth at all boundedly moving centers

The exceptional set is chosen before the sequence and before the
choice of tangent space. Only rational threshold sets enter the
countable intersection.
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

theorem HasMovingDensity.ball_volumes (hx : HasMovingDensity n K μ x θ) (hn : 1 ≤ n)
    {w : ℕ → Y} {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {C : ℝ} (hw : ∀ᶠ i in atTop, dist (w i) x ≤ C * ρ i) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => μ.real (ball (w i) (R*ρ i)) / ρ i^n) atTop
      (𝓝 (θ*(euclideanUnitBallVolume n * R^n))) := by
  apply ratio_blowup_volume hr ht (a := fun i s => μ.real (ball (w i) s)) (K := K) hn hR
  apply hx w _ (fun i => mul_pos hR (hr i)) (by simpa using ht.const_mul R) (C/R)
  filter_upwards [hw] with i hi
  rwa [← mul_assoc,div_mul_cancel₀ _ hR.ne']

variable [ProperSpace Y] [IsFiniteMeasureOnCompacts μ]

theorem nearby_density_upper (hn : 1 ≤ n)
    (hd : ∀ q : ℚ, θ < q → ∀ (w : ℕ → Y) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      ∀ C : ℝ, (∀ᶠ i in atTop, dist (w i) x ≤ C * δ i) →
        ∀ᶠ i in atTop, ∃ y ∈ densitySublevel n K μ q, dist y (w i) ≤ δ i)
    {w : ℕ → Y} {ρ : ℕ → ℝ} (hr : ∀ i, 0 < ρ i) (ht : Tendsto ρ atTop (𝓝 0))
    {C : ℝ} (hw : ∀ᶠ i in atTop, dist (w i) x ≤ C * ρ i) {a : ℝ} (ha : θ < a) :
    ∀ᶠ i in atTop, volumeRatio n K μ (w i) (ρ i) < a := by
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn ha
  have ht' : Tendsto (fun R : ℝ => R) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq' := (ht'.pow n).const_mul (q:ℝ)
  rw [one_pow,mul_one] at hq'
  obtain ⟨R,hR,hRa⟩ := ((show ∀ᶠ R : ℝ in 𝓝[>] 1, 1 < R from self_mem_nhdsWithin).and
    (hq'.eventually (gt_mem_nhds hqa))).exists
  have hR₀ := zero_lt_one.trans hR
  have hε := sub_pos.mpr hR
  have he : Tendsto (fun i => (R-1)*ρ i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ht.const_mul (R-1)) (Eventually.of_forall fun i => mul_pos hε (hr i))
  have hnear := hd q hq w _ he (C/(R-1)) (by
    filter_upwards [hw] with i hi
    rwa [← mul_assoc,div_mul_cancel₀ _ hε.ne'])
  have hscale := (model_volume_dilation hn K hr ht hR₀).const_mul (q:ℝ)
  filter_upwards [hnear,hscale.eventually (gt_mem_nhds hRa)] with i hi hi'
  obtain ⟨y,hy,hy'⟩ := hi
  have hsub : ball (w i) (ρ i) ⊆ ball y (R*ρ i) := ball_subset_ball' (by
    linarith only [hy',dist_comm y (w i)])
  have hbound := (div_le_iff₀ (modelVolume_pos hn (sq_nonneg K) (mul_pos hR₀ (hr i)))).mp
    (hy _ (mul_pos hR₀ (hr i)))
  refine lt_of_le_of_lt ?_ hi'
  rw [volumeRatio,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((measureReal_mono hsub measure_ball_lt_top.ne).trans hbound)
    (modelVolume_pos hn (sq_nonneg K) (hr i)).le

variable [BorelSpace Y] [μ.IsOpenPosMeasure]

theorem RelativeVolumeComparison.ae_moving_density
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (hu : ∀ x : Y, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ modelVolume n (K^2) r) :
    ∀ᵐ x ∂μ, ∃ θ : ℝ, θ ∈ Ioc (0:ℝ) 1 ∧ HasMovingDensity n K μ x θ := by
  let _ := h.local_doubling hn
  have hall := ae_all_iff.mpr fun q : ℚ =>
    ae_nearby_mem (μ := μ) (h.closed_sublevel hn (q:ℝ)).measurableSet
  filter_upwards [hall] with x hx
  obtain ⟨θ,hθ,hmax,hd,_⟩ := h.density hn x (hu x)
  refine ⟨θ,hθ,?_⟩
  intro w ρ hr ht C hw
  have hw' : Tendsto w atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hw
      (by simpa using ht.const_mul C)
  rw [tendsto_order]
  exact ⟨fun _ ha => h.ratio_lower hn hd hw' hr ht ha,fun _ ha =>
    nearby_density_upper hn (fun q hq => hx q fun s hs => (hmax s hs).trans hq.le) hr ht hw ha⟩

end CheegerColding
