import CheegerColding.VolumeDensity
import CheegerColding.ScaledVolume
import CheegerColding.PointedDiagonal

/-!
# Smooth realizations of tangent spaces with all centered volumes

After taking a measured limit, compare volume ratios at the squared
scale and its square root. The two radii trap every fixed rescaled
radius. The same diagonal realizes pointed metric convergence and the
volume law at the tangent vertex.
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
    {T : Type*} [MetricSpace T] {v : T}

theorem MeasuredLimit.source_ratio (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) (z : Y) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun j => volumeRatio (m+1) K (M j).volume (L.sample j z) s) atTop
      (𝓝 (volumeRatio (m+1) K μ z s)) := by
  let _ : ∀ j, ProperSpace (X j) := fun j => (M j).proper
  have ht := H.ball_volume_tendsto (continuous_modelVolume (m+1) (K^2))
    (fun _ hr => modelVolume_pos (by omega) (sq_nonneg K) hr)
    (Eventually.of_forall fun i => (M i).bishop_gromov (hk i)) z (fun i => L.sample i z)
    (by simp) hs _ tendsto_const_nhds
  exact ht.1.div_const _

theorem TangentAt.smooth_volume (A : TangentAt z v)
    (M : ∀ j, RicciModel m (k j) (X j)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    {θ : ℝ} (hθ : Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 θ)) :
    ∃ (Z : ℕ → Type u) (_ : ∀ i, MetricSpace (Z i)) (_ : ∀ i, MeasurableSpace (Z i))
        (_ : ∀ i, BorelSpace (Z i)) (q : ∀ i, Z i)
        (κ : ℕ → ℝ) (N : ∀ i, RicciModel m (κ i) (Z i)),
      Tendsto κ atTop (𝓝 0) ∧ Nonempty (PointedLimit v Z q) ∧
      ∀ R : ℝ, 0 < R →
        Tendsto (fun i => (N i).volume.real (ball (q i) R)) atTop
          (𝓝 (θ*(euclideanUnitBallVolume (m+1) * R^(m+1)))) := by
  let r := A.scale
  let ρ (i : ℕ) := (r i).val
  have hr (i : ℕ) : 0 < ρ i := (r i).property
  have ht : Tendsto ρ atTop (𝓝 0) := A.vanishes
  have hn : 1 ≤ m+1 := by omega
  obtain ⟨P,hP,hdiag⟩ := diagonal_ratios hr ht
    (fun j => ((M j).bishop_gromov (hk j)).antitone_ratio hn (L.sample j z))
    (H.source_ratio M hk z) hθ
  choose Z dZ bZ hZ N e he heV using fun i j => (M j).exists_volume_rescaling (r i)
  let _ : ∀ i j, MetricSpace (Z i j) := dZ
  let _ : ∀ i j, MeasurableSpace (Z i j) := bZ
  let _ : ∀ i j, BorelSpace (Z i j) := hZ
  let q (i j : ℕ) := e i j (L.sample j z)
  let B (i : ℕ) : PointedLimit (⟨z⟩ : Rescaling Y (r i)) (Z i) (q i) :=
    (L.recenter z).scaleEquiv (r i) (e i) (he i)
  obtain ⟨j,hj,hB⟩ := A.limit.diagonal B hP
  refine ⟨(fun i => Z i (j i)),fun i => dZ i (j i),fun i => bZ i (j i),fun i => hZ i (j i),
    fun i => q i (j i),fun i => k (j i)*ρ i,fun i => N i (j i),?_,hB,?_⟩
  · have hupper : Tendsto (fun i => K*ρ i) atTop (𝓝 0) := by simpa using ht.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (N i (j i)).nonneg) (fun i => mul_le_mul_of_nonneg_right (hk _) (hr i).le)
  · intro R hR
    have ha := ratio_blowup_volume hr ht (a := fun i s =>
      (M (j i)).volume.real (ball (L.sample (j i) z) s)) (K := K) hn hR (hdiag j hj R hR)
    exact ha.congr' (Eventually.of_forall fun i => (heV i (j i) (L.sample (j i) z) R).symm)

end CheegerColding
