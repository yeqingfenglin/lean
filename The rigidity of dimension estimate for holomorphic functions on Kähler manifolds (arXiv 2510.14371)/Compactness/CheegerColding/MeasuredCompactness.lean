import CheegerColding.MetricCompactness
import CheegerColding.RegularRank

/-!
# Pointed measured compactness under a common Ricci lower bound

Both extractions are recorded by one strictly increasing subsequence.
The measure is normalized by the volume of the marked unit ball of
each source. No lower bound on these volumes is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- The metric and measured limits use the same sample maps. The last
conclusion includes a tangent realizing the Euclidean rank at almost
every point. It applies in real dimension at least two. -/
theorem ricci_measured_compactness (p : ∀ i, X i) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y)
      (L : PointedLimit o (fun i => X (φ i)) (fun i => p (φ i))) (μ : Measure Y),
      StrictMono φ ∧ HasSegments Y ∧
      Nonempty (MeasuredLimit L (fun i => (M (φ i)).normalizedVolume (p (φ i))) μ) ∧
      μ.Regular ∧ μ.IsOpenPosMeasure ∧ μ (ball o 1) = 1 ∧
      RelativeVolumeComparison μ (modelVolume (m+1) (K^2)) ∧
      (∀ y : Y, ∀ R : ℝ, 0 < R → μ (sphere y R) = 0 ∧
        ∀ q : ∀ i, X (φ i), Tendsto (fun i => dist (q i) (L.sample i y)) atTop (𝓝 0) →
        ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 R) →
          Tendsto (fun i => (M (φ i)).volume.real (ball (q i) (s i)) /
            (M (φ i)).volume.real (ball (p (φ i)) 1)) atTop (𝓝 (μ.real (ball y R))) ∧
          Tendsto (fun i => (M (φ i)).volume.real (closedBall (q i) (s i)) /
            (M (φ i)).volume.real (ball (p (φ i)) 1)) atTop (𝓝 (μ.real (ball y R)))) ∧
      (0 < m → ∀ᵐ y ∂μ, ∃ j : ℕ, j ≤ m+1 ∧
        Nonempty (TangentAt y (0 : EuclideanSpace ℝ (Fin j))) ∧ IsRegularPoint.{0} j y) := by
  obtain ⟨ψ,Y,d,o,hψ,hY,hs,⟨L⟩⟩ := ricci_compactness p M hk
  let _ : MetricSpace Y := d
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨τ,μ,hτ,⟨H⟩,hr,hp,hu,hb,hvol⟩ := L.renormalized_volume
    (fun i => M (ψ i)) (fun i => hk (ψ i))
  refine ⟨ψ ∘ τ,Y,d,hY,borel Y,⟨rfl⟩,o,L.subseq hτ,μ,
    hψ.comp hτ,hs,⟨H⟩,hr,hp,hu,hb,hvol,fun hm => ?_⟩
  filter_upwards [MeasuredLimit.ae_regular_rank hm (fun i => M (ψ (τ i)))
    (fun i => hk (ψ (τ i))) (fun i => unit_weight_ne_top M p (ψ (τ i))) H] with y hy
  obtain ⟨j,hj,_,ht,hreg⟩ := hy
  exact ⟨j,hj,ht,hreg⟩

end CheegerColding
