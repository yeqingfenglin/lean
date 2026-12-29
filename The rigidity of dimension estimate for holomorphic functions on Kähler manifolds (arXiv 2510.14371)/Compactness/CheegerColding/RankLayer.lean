import CheegerColding.BorelStrata
import CheegerColding.RegularRank
import CheegerColding.CodimensionTwo

/-!
# Borel decomposition according to the largest Euclidean splitting of a tangent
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
    {w : ℕ → ℝ≥0∞} {j l : ℕ}

def rankLayer (j : ℕ) (Y : Type*) [MetricSpace Y] : Set Y :=
  stratum j Y \ ⋃ k : ℕ, ⋃ _ : k < j, stratum k Y

theorem rankLayer_unique {Z : Type*} [MetricSpace Z] {x : Z}
    (hj : x ∈ rankLayer j Z) (hl : x ∈ rankLayer l Z) : j = l := by
  rcases lt_trichotomy j l with h|h|h
  · exact (hl.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hj.1⟩⟩)).elim
  · exact h
  · exact (hj.2 (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨h,hl.1⟩⟩)).elim

omit [ProperSpace Y] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem PointedLimit.measurable_rankLayer (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) (j : ℕ) :
    MeasurableSet (rankLayer j Y) :=
  (L.measurable_stratum hm M hk j).diff
    (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => L.measurable_stratum hm M hk l)

omit [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem PointedLimit.mem_rankLayer (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (h : z ∈ stratum j Y) (A : TangentAt z (0 : EuclideanSpace ℝ (Fin j))) :
    z ∈ rankLayer j Y := by
  refine ⟨h,?_⟩
  intro he
  obtain ⟨l,hl⟩ := mem_iUnion.mp he
  obtain ⟨hlt,hz⟩ := mem_iUnion.mp hl
  apply hz _ _ A
  apply ((A.splits_lines L hm M hk).splitsEuclidean_iff _).mpr
  exact HasFlat.mono (l := j) ⟨id,isometry_id,rfl⟩ hlt

theorem MeasuredLimit.ae_rankLayer (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ) :
    ∀ᵐ x ∂μ, ∃ j : ℕ, j ≤ m+1 ∧ x ∈ rankLayer j Y ∧
      Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j))) ∧ IsRegularPoint.{0} j x := by
  filter_upwards [H.ae_regular_rank hm M hk hw] with x hx
  obtain ⟨j,hj,hxs,⟨A⟩,hreg⟩ := hx
  exact ⟨j,hj,L.mem_rankLayer hm M hk hxs A,⟨A⟩,hreg⟩

end CheegerColding
