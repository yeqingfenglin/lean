import CheegerColding.BishopGromov
import CheegerColding.MovingVolume

/-!
# Renormalized volume convergence, including collapsing sequences

A single subsequence works for all centers and positive radii, even if
the centers and radii move. Its limit has full support, unit mass on
the marked unit ball and the original Bishop–Gromov comparison.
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
theorem RelativeVolumeComparison.full_support [IsFiniteMeasureOnCompacts μ]
    (h : RelativeVolumeComparison μ V) (hp : ∀ r, 0 < r → 0 < V r)
    (h₁ : 0 < μ.real (ball o 1)) : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨y,hy⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU y hy
  let R := 1 + dist o y + r
  have hsub : ball o 1 ⊆ ball y R := by
    intro x hx
    apply mem_ball.mpr
    unfold R
    linarith only [dist_triangle x o y,mem_ball.mp hx,hr]
  have hrR : r ≤ R := by unfold R; linarith [dist_nonneg (x := o) (y := y)]
  have hb := h₁.trans_le (measureReal_mono hsub measure_ball_lt_top.ne)
  have hpos := (mul_pos hb (hp r hr)).trans_le (h y hr hrR)
  intro hu
  have hzero := measure_mono_null hs hu
  rw [Measure.real,hzero,ENNReal.toReal_zero,zero_mul] at hpos
  exact lt_irrefl _ hpos

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {m : ℕ} {k : ℕ → ℝ} {K : ℝ}

theorem PointedLimit.renormalized_volume (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => (M (φ i)).normalizedVolume (p (φ i))) μ) ∧
      μ.Regular ∧ μ.IsOpenPosMeasure ∧ μ (ball o 1) = 1 ∧
      RelativeVolumeComparison μ (modelVolume (m+1) (K^2)) ∧
      ∀ y : Y, ∀ r : ℝ, 0 < r → μ (sphere y r) = 0 ∧
        ∀ (q : ∀ i, X (φ i)), Tendsto (fun i => dist (q i) (L.sample (φ i) y)) atTop (𝓝 0) →
        ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 r) →
          Tendsto (fun i => (M (φ i)).volume.real (ball (q i) (s i)) /
            (M (φ i)).volume.real (ball (p (φ i)) 1)) atTop (𝓝 (μ.real (ball y r))) ∧
          Tendsto (fun i => (M (φ i)).volume.real (closedBall (q i) (s i)) /
            (M (φ i)).volume.real (ball (p (φ i)) 1)) atTop (𝓝 (μ.real (ball y r))) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let ν (i : ℕ) := (M i).normalizedVolume (p i)
  let V := modelVolume (m+1) (K^2)
  have hc : Continuous V := continuous_modelVolume _ _
  have hp (r : ℝ) (hr : 0 < r) : 0 < V r :=
    modelVolume_pos (by omega) (sq_nonneg K) hr
  have hb (i : ℕ) : RelativeVolumeComparison (ν i) V := (M i).normalized_comparison (hk i) (p i)
  have hu (i : ℕ) : (ν i).real (ball (p i) 1) = 1 := by
    rw [Measure.real,show ν i (ball (p i) 1) = 1 from (M i).normalizedVolume_unit _,ENNReal.toReal_one]
  have hbound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ᶠ i in atTop, (ν i).real (ball (p i) R) ≤ C := by
    refine ⟨V (R+1)/V 1,Eventually.of_forall fun i => ?_⟩
    have h := (hb i).ball_bound hp (p i) zero_lt_one (show 1 ≤ R+1 by linarith)
    rw [hu,mul_one] at h
    exact (measureReal_mono (ball_subset_ball (lt_add_one R).le) measure_ball_lt_top.ne).trans h
  obtain ⟨φ,μ,hφ,⟨H⟩⟩ := L.measured_subsequence ν hbound
  let _ := H.regular
  have hb' : ∀ᶠ i in atTop, RelativeVolumeComparison (ν (φ i)) V :=
    Eventually.of_forall (fun i => hb (φ i))
  have hlim := H.relative_comparison hc hp hb'
  have h₁ : μ.real (ball o 1) = 1 := by
    have h := (H.ball_volume_tendsto hc hp hb' o (fun i => p (φ i))
      (by simp [PointedLimit.subseq,L.base]) zero_lt_one _ tendsto_const_nhds).1
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hu (φ i)).symm))
  have hunit : μ (ball o 1) = 1 := by
    have h := congrArg ENNReal.ofReal h₁
    rwa [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,ENNReal.ofReal_one] at h
  refine ⟨φ,μ,hφ,⟨H⟩,H.regular,hlim.full_support hp (by rw [h₁]; norm_num),hunit,hlim,?_⟩
  intro y r hr
  refine ⟨H.sphere_null hc hp hb' y hr,?_⟩
  intro q hq s hs
  simpa only [ν,RicciModel.normalizedVolume_real] using H.ball_volume_tendsto hc hp hb' y q hq hr s hs

end CheegerColding
