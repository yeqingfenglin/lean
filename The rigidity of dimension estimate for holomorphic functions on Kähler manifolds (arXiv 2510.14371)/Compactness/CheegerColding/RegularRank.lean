import CheegerColding.PositiveFrames
import CheegerColding.DistanceRank
import CheegerColding.MaximalTangent

/-!
# Almost everywhere Euclidean regularity including collapse

Maximal rank is defined by existence of one splitting tangent. An accurate
frame transfers that rank to all tangents. Density of the quantitative
strata rules out a remaining factor, even without a volume lower bound.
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
    {w : ℕ → ℝ≥0∞}

theorem MeasuredLimit.ae_regular_rank (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ) :
    ∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ x ∈ stratum j Y ∧
      Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j))) ∧ IsRegularPoint.{0} j x := by
  let _ := H.regular
  let _ := (H.weighted_geometry M hk hw).1
  choose ε hε hsmall using fun j => frame_tolerance j (by norm_num : (0:ℝ) < 1/2)
  have hF := ae_all_iff.mpr fun j => H.ae_distance_frame hm M hk hw j (hε j)
  filter_upwards [L.ae_euclidean_tangent (μ := μ) hm M hk,
    L.ae_maximal_tangent_rigidity (μ := μ) hm M hk,hF] with x hx hh hf
  obtain ⟨j,hj,hxs,hA⟩ := hx
  obtain ⟨F,h⟩ := hf j hA
  refine ⟨j,hj,hxs,hA,?_⟩
  intro T _ _ v A
  have hs := L.hasSegments fun i => (M i).hasSegments
  exact hh j hxs T v A (h.splitting A hs (A.splits_lines L hm M hk) (hε j).le
    (hsmall j) (hxs T v A))

theorem MeasuredLimit.ae_regular_normalized (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ) :
    ∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ IsRegularPoint.{0} j x := by
  filter_upwards [MeasuredLimit.ae_regular_rank hm M hk (unit_weight_ne_top M p) H]
    with x hx
  obtain ⟨j,hj,_,_,h⟩ := hx
  exact ⟨j,hj,h⟩

theorem PointedLimit.renormalized_regular (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => (M (φ i)).normalizedVolume (p (φ i))) μ) ∧
      μ.Regular ∧ μ.IsOpenPosMeasure ∧ μ (ball o 1) = 1 ∧
      ∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ IsRegularPoint.{0} j x := by
  obtain ⟨φ,ν,hφ,⟨H⟩,hreg,hpos,hunit,_⟩ := L.renormalized_volume M hk
  refine ⟨φ,ν,hφ,⟨H⟩,hreg,hpos,hunit,?_⟩
  exact H.ae_regular_normalized hm (fun i => M (φ i)) (fun i => hk (φ i))

end CheegerColding
