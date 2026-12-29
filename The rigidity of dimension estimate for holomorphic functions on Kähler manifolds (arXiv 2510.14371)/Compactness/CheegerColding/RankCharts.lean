import CheegerColding.DistancePiece
import CheegerColding.ChartFamily

/-!
# Countable rectifiability with respect to a renormalized limit measure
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
    {w : ℕ → ℝ≥0∞} {D : ℝ} {j : ℕ}

/-- Compact disjoint charts with local distance control against ambient
points. Every point of each chart has the specified regular rank. -/
def DistanceAtlas (n : ℕ) (D : ℝ) {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) : Prop :=
  ∃ C : Set (Set Y), C.Countable ∧
    (∀ S ∈ C, IsCompact S ∧ ∃ j : ℕ, j ≤ n ∧ RegularDistancePiece j D S) ∧
    C.PairwiseDisjoint id ∧ μ (⋃₀ C)ᶜ = 0

theorem MeasuredLimit.distance_atlas (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hD : 1 < D) :
    DistanceAtlas (m+1) D μ := by
  let _ := H.regular
  exact disjoint_compact_family (fun _ hA hp => H.distance_piece hm M hk hw hD hA hp)

theorem MeasuredLimit.rank_rectifiable (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (j : ℕ) (hD : 1 < D) :
    CountablyCharted j D (μ.restrict (rankLayer j Y)) := by
  let _ := H.regular
  apply countably_charted_of_compact_pieces
  intro A hA hp
  rw [Measure.restrict_apply hA] at hp
  obtain ⟨B,hB,hc,hp',hs,_,F,hbi,_⟩ := H.distance_piece_in_layer hm M hk hw hD hA hp
  refine ⟨B,hB,hc,?_,F.coordinates,hbi⟩
  rwa [Measure.restrict_apply hc.measurableSet,inter_eq_left.mpr hs]

theorem MeasuredLimit.normalized_rectifiable (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ)
    (hD : 1 < D) :
    DistanceAtlas (m+1) D μ :=
  MeasuredLimit.distance_atlas hm M hk (unit_weight_ne_top M p) H hD

theorem PointedLimit.renormalized_rectifiable (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => (M (φ i)).normalizedVolume (p (φ i))) μ) ∧
      μ.Regular ∧ μ.IsOpenPosMeasure ∧ μ (ball o 1) = 1 ∧
      (∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ IsRegularPoint.{0} j x) ∧
      ∀ D : ℝ, 1 < D → DistanceAtlas (m+1) D μ := by
  obtain ⟨φ,ν,hφ,⟨H⟩,hreg,hpos,hunit,ha⟩ := L.renormalized_regular hm M hk
  exact ⟨φ,ν,hφ,⟨H⟩,hreg,hpos,hunit,ha,fun _ hD =>
    H.normalized_rectifiable hm (fun i => M (φ i)) (fun i => hk (φ i)) hD⟩

end CheegerColding
