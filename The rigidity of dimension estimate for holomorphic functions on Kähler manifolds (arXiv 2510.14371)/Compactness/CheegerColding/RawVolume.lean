import CheegerColding.RenormalizedVolume

/-!
# Subsequences for ordinary Riemannian volume

There is no normalization in this file. A lower bound on marked unit
ball volume gives a limit of full support. If those unit ball volumes
tend to zero, the limit measure is identically zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y]
  {o : Y} {μ : Measure Y} {V : ℝ → ℝ}

omit [BorelSpace Y] in
theorem RelativeVolumeComparison.zero_of_unit_null [IsFiniteMeasureOnCompacts μ]
    (h : RelativeVolumeComparison μ V) (h₁ : 0 < V 1) (hzero : μ.real (ball o 1) = 0) :
    μ = 0 := by
  have hnull (j : ℕ) : μ (ball o ((j : ℝ)+1)) = 0 := by
    have hh := h o zero_lt_one (show 1 ≤ (j:ℝ)+1 by simp)
    rw [hzero,zero_mul] at hh
    have h₀ : μ.real (ball o ((j : ℝ)+1)) = 0 :=
      le_antisymm (le_of_mul_le_mul_right (by simpa only [zero_mul] using hh) h₁)
        measureReal_nonneg
    have he := congrArg ENNReal.ofReal h₀
    rwa [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,ENNReal.ofReal_zero] at he
  apply Measure.measure_univ_eq_zero.mp
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro y _
  obtain ⟨j,hj⟩ := exists_nat_gt (dist y o)
  exact mem_iUnion.mpr ⟨j,mem_ball.mpr (by linarith)⟩

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {m : ℕ} {k : ℕ → ℝ} {K : ℝ}

theorem PointedLimit.raw_volume (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => (M (φ i)).volume) μ) ∧
      μ.Regular ∧ RelativeVolumeComparison μ (modelVolume (m+1) (K^2)) ∧
      (∀ v : ℝ, 0 < v → (∀ᶠ i in atTop, v ≤ (M i).volume.real (ball (p i) 1)) →
        v ≤ μ.real (ball o 1) ∧ μ.IsOpenPosMeasure) ∧
      (Tendsto (fun i => (M i).volume.real (ball (p i) 1)) atTop (𝓝 0) → μ = 0) ∧
      ∀ y : Y, ∀ r : ℝ, 0 < r →
        μ.real (ball y r) ≤ modelVolume (m+1) (K^2) r ∧ μ (sphere y r) = 0 ∧
        ∀ (q : ∀ i, X (φ i)), Tendsto (fun i => dist (q i) (L.sample (φ i) y)) atTop (𝓝 0) →
        ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 r) →
          Tendsto (fun i => (M (φ i)).volume.real (ball (q i) (s i))) atTop (𝓝 (μ.real (ball y r))) ∧
          Tendsto (fun i => (M (φ i)).volume.real (closedBall (q i) (s i))) atTop
            (𝓝 (μ.real (ball y r))) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let V := modelVolume (m+1) (K^2)
  have hc : Continuous V := continuous_modelVolume _ _
  have hp (r : ℝ) (hr : 0 < r) : 0 < V r := modelVolume_pos (by omega) (sq_nonneg K) hr
  obtain ⟨φ,μ,hφ,⟨H⟩⟩ := L.measured_subsequence (fun i => (M i).volume)
    (fun R hR => ⟨V R,Eventually.of_forall fun i => (M i).volume_le_model (hk i) _ hR⟩)
  let _ := H.regular
  have hb : ∀ᶠ i in atTop, RelativeVolumeComparison (M (φ i)).volume V :=
    Eventually.of_forall (fun i => (M (φ i)).bishop_gromov (hk _))
  have hlim := H.relative_comparison hc hp hb
  have hu := (H.ball_volume_tendsto hc hp hb o (fun i => p (φ i))
    (by simp [PointedLimit.subseq,L.base]) zero_lt_one _ tendsto_const_nhds).1
  refine ⟨φ,μ,hφ,⟨H⟩,H.regular,hlim,?_,?_,?_⟩
  · intro v hv hv'
    have hl := ge_of_tendsto hu (hφ.tendsto_atTop.eventually hv')
    exact ⟨hl,hlim.full_support hp (hv.trans_le hl)⟩
  · intro hzero
    exact hlim.zero_of_unit_null (hp 1 zero_lt_one)
      (tendsto_nhds_unique hu (hzero.comp hφ.tendsto_atTop))
  · intro y r hr
    have ht := (H.ball_volume_tendsto hc hp hb y (fun i => L.sample (φ i) y)
      (by simp [PointedLimit.subseq]) hr _ tendsto_const_nhds).1
    exact ⟨le_of_tendsto ht (Eventually.of_forall fun i =>
      (M (φ i)).volume_le_model (hk _) _ hr),H.sphere_null hc hp hb y hr,
      fun q hq => H.ball_volume_tendsto hc hp hb y q hq hr⟩

end CheegerColding
