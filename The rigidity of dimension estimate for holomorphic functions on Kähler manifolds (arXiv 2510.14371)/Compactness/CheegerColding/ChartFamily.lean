import CheegerColding.BiChart
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Disjoint compact coordinate pieces

A maximal disjoint family of positive mass pieces is countable by
sigma-finiteness. The local hypothesis applies to its measurable
complement.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} {n : ℕ} {D : ℝ}

/-- A disjoint countable cover up to a null set by compact sets with
bi-Lipschitz coordinates in Euclidean space. -/
def CountablyCharted {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (n : ℕ) (D : ℝ) (μ : Measure Y) : Prop :=
  ∃ C : Set (Set Y), C.Countable ∧ (∀ S ∈ C, IsCompact S ∧ HasEuclideanChart n D S) ∧
    C.PairwiseDisjoint id ∧ μ (⋃₀ C)ᶜ = 0

omit [BorelSpace Y] in
theorem CountablyCharted.of_ac {ν : Measure Y} (h : CountablyCharted n D μ)
    (hac : ν ≪ μ) : CountablyCharted n D ν := by
  obtain ⟨C,hc,hS,hd,hμ⟩ := h
  exact ⟨C,hc,hS,hd,hac hμ⟩

theorem disjoint_compact_family [SFinite μ] {P : Set Y → Prop}
    (hpiece : ∀ A : Set Y, MeasurableSet A → μ A ≠ 0 →
      ∃ S ⊆ A, IsCompact S ∧ 0 < μ S ∧ P S) :
    ∃ C : Set (Set Y), C.Countable ∧ (∀ S ∈ C, IsCompact S ∧ P S) ∧
      C.PairwiseDisjoint id ∧ μ (⋃₀ C)ᶜ = 0 := by
  let B := {S : Set Y | IsCompact S ∧ 0 < μ S ∧ P S}
  let T := {u : Set (Set Y) | u ⊆ B ∧ u.PairwiseDisjoint id}
  obtain ⟨u,hu⟩ : ∃ a, Maximal (fun x => x ∈ T) a := by
    refine zorn_subset _ fun U hU hc => ⟨⋃₀ U,⟨?_,?_⟩,fun s hs => subset_sUnion_of_mem hs⟩
    · exact sUnion_subset_iff.mpr fun s hs => (hU hs).1
    · exact (pairwiseDisjoint_sUnion hc.directedOn).2 fun s hs => (hU hs).2
  have hcnt := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun i : u => i.val)
    (fun i => (hu.prop.1 i.property).1.measurableSet)
    (fun i j hij => hu.prop.2 i.property j.property (fun he => hij (Subtype.ext he)))
  have hc : u.Countable := countable_coe_iff.mp (countable_univ_iff.mp
    (hcnt.mono fun i _ => (hu.prop.1 i.property).2.1))
  refine ⟨u,hc,fun S hs => ⟨(hu.prop.1 hs).1,(hu.prop.1 hs).2.2⟩,hu.prop.2,?_⟩
  by_contra hn
  have hb := MeasurableSet.sUnion hc fun S hs => (hu.prop.1 hs).1.measurableSet
  obtain ⟨S,hsub,hS,hp,hf⟩ := hpiece _ hb.compl hn
  have hd (J : Set Y) (hj : J ∈ u) : Disjoint S J := disjoint_left.mpr fun _ hx hxj =>
    hsub hx (mem_sUnion_of_mem hxj hj)
  have hnew : S ∈ u := hu.mem_of_prop_insert
    ⟨insert_subset_iff.mpr ⟨⟨hS,hp,hf⟩,hu.prop.1⟩,hu.prop.2.insert fun J hj _ => hd J hj⟩
  exact hp.ne' (by rw [show S = ∅ from disjoint_self.mp (hd S hnew),measure_empty])

theorem countably_charted_of_compact_pieces [SFinite μ]
    (hpiece : ∀ A : Set Y, MeasurableSet A → μ A ≠ 0 →
      ∃ S ⊆ A, IsCompact S ∧ 0 < μ S ∧ HasEuclideanChart n D S) :
    CountablyCharted n D μ :=
  disjoint_compact_family hpiece

end CheegerColding
