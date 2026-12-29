import CheegerColding.ControlSet
import CheegerColding.RankLayer

/-!
# Distance coordinates on compact pieces of prescribed rank

The second endpoint in the local two-sided distance estimate can be
any nearby point of the ambient space. The compact piece itself lies
entirely in the prescribed regular locus.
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

def RegularDistancePiece (j : ℕ) (D : ℝ) {Y : Type*} [MetricSpace Y] (S : Set Y) : Prop :=
  S ⊆ rankLayer j Y ∧ (∀ x ∈ S, IsRegularPoint.{0} j x) ∧
    ∃ F : DistanceFrame j Y, BiLipOn D S F.coordinates ∧
      ∃ r : ℝ, 0 < r ∧ S ⊆ controlSet D r F.coordinates

theorem MeasuredLimit.distance_piece_in_layer (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hD : 1 < D) {A : Set Y} (hA : MeasurableSet A) (hs : μ (A ∩ rankLayer j Y) ≠ 0) :
    ∃ B ⊆ A, IsCompact B ∧ 0 < μ B ∧ RegularDistancePiece j D B := by
  let _ := H.regular
  obtain ⟨ε,hε,hcontrol⟩ := regular_distance_tolerance L hm M hk j hD
  obtain ⟨N,hN,hmeas,hnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (H.ae_rankLayer hm M hk hw))
  let T := (A ∩ rankLayer j Y) \ N
  have hT : MeasurableSet T := (hA.inter (L.measurable_rankLayer hm M hk j)).diff hmeas
  have hp : μ T ≠ 0 := by
    intro ht
    apply hs
    exact measure_mono_null (show A ∩ rankLayer j Y ⊆ T ∪ N by
      intro x hx; by_cases h : x ∈ N
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩) (measure_union_null ht hnull)
  have hgood (x) (hx : x ∈ T) :
      Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j))) ∧ IsRegularPoint.{0} j x := by
    have hh : ∃ l : ℕ, l ≤ m+1 ∧ x ∈ rankLayer l Y ∧
        Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin l))) ∧ IsRegularPoint.{0} l x :=
      Classical.byContradiction (fun hn => hx.2 (hN hn))
    obtain ⟨l,_,hl,ha,hb⟩ := hh
    obtain rfl := rankLayer_unique hx.1.2 hl
    exact ⟨ha,hb⟩
  obtain ⟨F,hF⟩ := H.positive_distance_frame hm M hk hw hε hp (j := j)
    (fun x hx => (hgood x hx).1)
  obtain ⟨B,hB,hc,hp',hbi,hr⟩ := compact_control_piece hT
    (S := {x | x ∈ T ∧ F.Accurate ε x}) (fun _ hx => hx.1) hF F.continuous_coordinates
    (D := D) (fun x hx => hcontrol F x (hgood x hx.1).2 hx.2)
  exact ⟨B,fun _ hx => (hB hx).1.1,hc,hp',fun _ hx => (hB hx).1.2,
    fun x hx => (hgood x (hB hx)).2,F,hbi,hr⟩

theorem MeasuredLimit.distance_piece (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hD : 1 < D) {A : Set Y} (hA : MeasurableSet A) (hs : μ A ≠ 0) :
    ∃ B ⊆ A, IsCompact B ∧ 0 < μ B ∧ ∃ j : ℕ, j ≤ m+1 ∧ RegularDistancePiece j D B := by
  have hx : A ≤ᵐ[μ] ⋃ j : ℕ, ⋃ _ : j ≤ m+1, A ∩ rankLayer j Y := by
    filter_upwards [H.ae_rankLayer hm M hk hw] with x hx ha
    obtain ⟨l,hl,hxl,_⟩ := hx
    exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hl,ha,hxl⟩⟩
  obtain ⟨l,hl,ht⟩ : ∃ l : ℕ, l ≤ m+1 ∧ μ (A ∩ rankLayer l Y) ≠ 0 := by
    by_contra! h
    exact hs (nonpos_iff_eq_zero.mp ((measure_mono_ae hx).trans
      (measure_iUnion_null fun j => measure_iUnion_null fun hj => h j hj).le))
  obtain ⟨B,hB,hc,hp,h⟩ := H.distance_piece_in_layer hm M hk hw hD hA ht
  exact ⟨B,hB,hc,hp,l,hl,h⟩

end CheegerColding
