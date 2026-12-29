import CheegerColding.TangentSamples
import CheegerColding.TypicalDensity
import CheegerColding.VolumeCone
import CheegerColding.RadialSurjection

/-!
# Uniform volume growth in every tangent at a typical point

Measure contraction with zero curvature loss and exact growth around
all centers allow arbitrary extensions of every pair of points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {T : Type*} [MetricSpace T] {v : T} [ProperSpace T]

theorem TangentAt.uniform_volume [MeasurableSpace T] [BorelSpace T]
    (A : TangentAt z v) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    {θ : ℝ} (hp : 0 < θ) (hθ : HasMovingDensity (m+1) K μ z θ) :
    ∃ ν : Measure T, ν.Regular ∧ ν.IsOpenPosMeasure ∧
      CompactRadialComparison (m+1) 0 ν ∧
      ∀ w : T, ∀ R : ℝ, 0 < R →
        ν.real (ball w R) = θ*euclideanUnitBallVolume (m+1) * R^(m+1) := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,P,hs⟩ := A.smooth_samples M hk H
  obtain ⟨C,hC⟩ := hκ.bddAbove_range
  obtain ⟨φ,ν,hφ,⟨Q⟩,hreg,_,_,_,ht⟩ := P.raw_volume N (K := C) (fun i => hC (mem_range_self i))
  have hcomp := (Q.euclidean_comparison (fun i => N (φ i)) (hκ.comp hφ.tendsto_atTop)).1
  have hv (w : T) (R : ℝ) (hR : 0 < R) :
      ν.real (ball w R) = θ*euclideanUnitBallVolume (m+1) * R^(m+1) := by
    have h := ((ht w R hR).2.2 (fun i => P.sample (φ i) w) (by simp)
      (fun _ => R) tendsto_const_nhds).1
    have h' := hθ.ball_volumes (by omega) (fun i => (A.scale i).property) A.vanishes
      (w := fun i => (A.limit.sample i w).val) (A.sample_bound w) hR
    rw [mul_assoc]
    exact tendsto_nhds_unique (h.congr_dist ((hs w R hR).comp hφ.tendsto_atTop))
      (h'.comp hφ.tendsto_atTop)
  let _ := hreg
  have h₁ : 0 < ν.real (ball v 1) := by
    rw [hv v 1 zero_lt_one,one_pow,mul_one]
    exact mul_pos hp (euclideanUnitBallVolume_pos _)
  let _ : ∀ i, ProperSpace (Z i) := fun i => (N i).proper
  have hrad := Q.radial_contraction (hκ.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => (N (φ i)).radial_comparison)
  exact ⟨ν,hreg,hcomp.full_support (fun r hr => pow_pos hr _) h₁,hrad,hv⟩

theorem TangentAt.uniform_extension (A : TangentAt z v)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    {θ : ℝ} (hp : 0 < θ) (hθ : HasMovingDensity (m+1) K μ z θ)
    (a x : T) (hx : x ≠ a) (D : ℝ) (hD : dist x a ≤ D) :
    ∃ b : T, dist a b = D ∧ dist a x + dist x b = D := by
  let _ : MeasurableSpace T := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  obtain ⟨ν,hreg,hpos,hrad,hvol⟩ := A.uniform_volume M hk H hp hθ
  let _ := hreg
  let _ := hpos
  exact hrad.extend_to (hvol a) hx hD

end CheegerColding
