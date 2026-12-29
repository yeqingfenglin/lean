import CheegerColding.TangentVolume
import CheegerColding.HausdorffControl
import CheegerColding.LimitContraction

/-!
# Volume cones in noncollapsed tangents

The limiting measure has exact Euclidean power growth at the vertex,
up to a constant density. At every other point it has nonnegative
Ricci volume comparison and the Euclidean upper bound. This section
only establishes the volume law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {n m : ℕ} {k : ℕ → ℝ} {K : ℝ}

theorem tendsto_model_zero (n : ℕ) (hk : Tendsto k atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => modelVolume n ((k i)^2) r) atTop (𝓝 (modelVolume n 0 r)) := by
  have ht : Tendsto (fun i => modelVolume n 0 r *
      Real.exp ((n-1:ℕ) * (Real.sqrt ((k i)^2)*r))) atTop (𝓝 (modelVolume n 0 r)) := by
    simpa using (((((hk.pow 2).sqrt).mul_const r).const_mul ((n-1:ℕ):ℝ)).rexp.const_mul
      (modelVolume n 0 r))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => modelVolume_zero_le (sq_nonneg _) hr.le)
    (fun _ => modelVolume_le_exp_mul_zero (sq_nonneg _) hr.le)

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}

theorem MeasuredLimit.euclidean_comparison (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    RelativeVolumeComparison μ (fun r => r^(m+1)) ∧
      ∀ y : Y, ∀ r : ℝ, 0 < r → μ.real (ball y r) ≤ euclideanUnitBallVolume (m+1) * r^(m+1) := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨C,hC⟩ := hk.bddAbove_range
  have hn : 1 ≤ m+1 := by omega
  have ht (y : Y) {r : ℝ} (hr : 0 < r) :
      Tendsto (fun i => (M i).volume.real (ball (L.sample i y) r)) atTop (𝓝 (μ.real (ball y r))) :=
    (H.ball_volume_tendsto (continuous_modelVolume (m+1) (C^2))
      (fun _ ha => modelVolume_pos hn (sq_nonneg C) ha)
      (Eventually.of_forall fun i => (M i).bishop_gromov (hC (mem_range_self i))) y
      (fun i => L.sample i y) (by simp) hr _ tendsto_const_nhds).1
  constructor
  · intro y r R hr hrR
    have hR := hr.trans_le hrR
    have h := le_of_tendsto_of_tendsto
      ((ht y hR).mul (tendsto_model_zero _ hk hr))
      ((ht y hr).mul (tendsto_model_zero _ hk hR))
      (Eventually.of_forall fun i => (M i).bishop_gromov le_rfl _ hr hrR)
    rw [modelVolume_zero_curvature hn,modelVolume_zero_curvature hn,← mul_assoc,← mul_assoc,
      mul_right_comm, mul_right_comm (μ.real (ball y r))] at h
    exact le_of_mul_le_mul_right h (euclideanUnitBallVolume_pos _)
  · intro y r hr
    have h := le_of_tendsto_of_tendsto (ht y hr) (tendsto_model_zero _ hk hr)
      (Eventually.of_forall fun i => (M i).volume_le_model le_rfl _ hr)
    rwa [modelVolume_zero_curvature hn] at h

theorem TangentAt.volume_cone {T : Type*} [MetricSpace T] [ProperSpace T]
    [MeasurableSpace T] [BorelSpace T] {v : T} (A : TangentAt z v)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    {θ : ℝ} (hp : 0 < θ) (hθ : Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 θ)) :
    ∃ ν : Measure T, ν.Regular ∧ ν.IsOpenPosMeasure ∧
      CompactRadialComparison (m+1) 0 ν ∧
      RelativeVolumeComparison ν (fun r => r^(m+1)) ∧
      (∀ y : T, ∀ r : ℝ, 0 < r → ν.real (ball y r) ≤ euclideanUnitBallVolume (m+1) * r^(m+1)) ∧
      ∀ R : ℝ, 0 < R →
        ν.real (ball v R) = θ*(euclideanUnitBallVolume (m+1) * R^(m+1)) := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,⟨P⟩,hvol⟩ := A.smooth_volume M hk H hθ
  obtain ⟨C,hC⟩ := hκ.bddAbove_range
  obtain ⟨φ,ν,hφ,⟨Q⟩,hreg,_,_,_,ht⟩ := P.raw_volume N (K := C) (fun i => hC (mem_range_self i))
  obtain ⟨hcomp,hu⟩ := Q.euclidean_comparison (fun i => N (φ i)) (hκ.comp hφ.tendsto_atTop)
  have hv (R : ℝ) (hR : 0 < R) :
      ν.real (ball v R) = θ*(euclideanUnitBallVolume (m+1) * R^(m+1)) := by
    have h := ((ht v R hR).2.2 (fun i => q (φ i)) (by simp [P.base])
      (fun _ => R) tendsto_const_nhds).1
    exact tendsto_nhds_unique h ((hvol R hR).comp hφ.tendsto_atTop)
  let _ := hreg
  have h₁ : 0 < ν.real (ball v 1) := by
    rw [hv 1 zero_lt_one,one_pow,mul_one]
    exact mul_pos hp (euclideanUnitBallVolume_pos _)
  let _ : ∀ i, ProperSpace (Z i) := fun i => (N i).proper
  have hrad := Q.radial_contraction (hκ.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => (N (φ i)).radial_comparison)
  exact ⟨ν,hreg,hcomp.full_support (fun r hr => pow_pos hr _) h₁,hrad,hcomp,hu,hv⟩

end CheegerColding
