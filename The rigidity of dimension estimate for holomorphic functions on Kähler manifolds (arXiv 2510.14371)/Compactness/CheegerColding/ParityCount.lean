import CheegerColding.ParityStar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A compact one-dimensional manifold cannot have one boundary point

A finite interval cover and its endpoints produce a finite incidence
relation. Counting twice would make an odd natural number even.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

variable {X : Type*} [TopologicalSpace X] {V : Set X} {p : X}

theorem odd_star_impossible (hV : V.Finite) (hp : p ∈ V)
    (h₁ : ∃ U, star V p = {U}) (h₂ : ∀ x ∈ V, x ≠ p →
      ∃ U W, U ≠ W ∧ star V x = {U,W}) : False := by
  classical
  let E := ⋃ x ∈ V, star V x
  have hf (x : X) (hx : x ∈ V) : (star V x).Finite := by
    by_cases he : x = p
    · obtain ⟨U,hU⟩ := h₁
      rw [he,hU]
      exact finite_singleton _
    obtain ⟨U,W,_,h⟩ := h₂ x hx he
    rw [h]
    exact (finite_singleton _).insert _
  have hE : E.Finite := hV.biUnion hf
  have he (U : Set X) (hu : U ∈ E) : Edge V U := by
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hu
    exact hx.1
  let count (x : X) (U : Set X) : ℕ := if x ∈ closure U then 1 else 0
  have hcol (U) (hu : U ∈ hE.toFinset) : ∑ x ∈ hV.toFinset, count x U = 2 := by
    have h := he U (hE.mem_toFinset.mp hu)
    obtain ⟨a,ha,b,hb,hn,hend⟩ := h.ends
    have eq : hV.toFinset.filter (fun x => x ∈ closure U) = {a,b} := by
      ext x
      simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Finset.mem_insert,
        Finset.mem_singleton]
      rw [← show x ∈ ({a,b} : Set X) ↔ x = a ∨ x = b by simp,← hend]
      exact ⟨fun hx => ⟨hx.2,fun h' => h.avoids x h' hx.1⟩,
        fun hx => ⟨h.boundary hx,hx.1⟩⟩
    simp [count,eq,hn]
  have hrow (x) (hx : x ∈ hV.toFinset) :
      ∑ U ∈ hE.toFinset, count x U = 1 + if x = p then 0 else 1 := by
    have eq (U) : U ∈ hE.toFinset.filter (fun U => x ∈ closure U) ↔ U ∈ star V x := by
      rw [Finset.mem_filter,hE.mem_toFinset]
      exact ⟨fun h => ⟨he _ h.1,h.2⟩,fun h => ⟨mem_iUnion₂.mpr
        ⟨x,hV.mem_toFinset.mp hx,h⟩,h.2⟩⟩
    by_cases hxp : x = p
    · obtain ⟨U,hU⟩ := h₁
      have hq : hE.toFinset.filter (fun U => x ∈ closure U) = {U} := by
        ext W
        rw [eq,hxp,hU]
        simp
      rw [if_pos hxp]
      simp [count,hq]
    obtain ⟨U,W,hn,hUW⟩ := h₂ x (hV.mem_toFinset.mp hx) hxp
    have hq : hE.toFinset.filter (fun U => x ∈ closure U) = {U,W} := by
      ext A
      rw [eq,hUW]
      simp
    simp [count,hq,hxp,hn]
  have htot := Finset.sum_comm (s := hV.toFinset) (t := hE.toFinset) (f := count)
  rw [Finset.sum_congr rfl hcol,← Finset.add_sum_erase _ _ (hV.mem_toFinset.mpr hp),
    hrow p (hV.mem_toFinset.mpr hp),if_pos rfl] at htot
  have hall : (∑ x ∈ hV.toFinset.erase p, ∑ U ∈ hE.toFinset, count x U) =
      ∑ _x ∈ hV.toFinset.erase p, (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    rw [hrow _ hx,if_neg hne]
  rw [hall] at htot
  simp only [Finset.sum_const,smul_eq_mul] at htot
  omega

variable [CompactSpace X] [T2Space X]

theorem single_endpoint (A : IntervalChart X) (hA : A.path A.l = p)
    (ha : IsOpen (A.path '' Ico A.l A.r))
    (h : ∀ x : X, x ≠ p → ∃ B : IntervalChart X, x ∈ B.path '' Ioo B.l B.r) : False := by
  classical
  have hh (x : X) : ∃ B : IntervalChart X,
      B.path '' Ioo B.l B.r ∪ A.path '' Ico A.l A.r ∈ 𝓝 x := by
    by_cases he : x = p
    · exact ⟨A,mem_of_superset (ha.mem_nhds
        ⟨A.l,⟨le_rfl,A.lt⟩,hA.trans he.symm⟩) subset_union_right⟩
    obtain ⟨B,hb⟩ := h x he
    exact ⟨B,mem_of_superset (B.opened.mem_nhds hb) subset_union_left⟩
  choose B hu using hh
  let U (x : X) := (B x).path '' Ioo (B x).l (B x).r ∪ A.path '' Ico A.l A.r
  obtain ⟨I,hI⟩ := CompactSpace.elim_nhds_subcover U hu
  let V := insert p (insert (A.path A.r) (⋃ x ∈ I, {(B x).path (B x).l,(B x).path (B x).r}))
  have hV : V.Finite := ((I.finite_toSet.biUnion (fun x _ =>
    (finite_singleton ((B x).path (B x).r)).insert ((B x).path (B x).l))).insert _).insert _
  have hp : p ∈ V := mem_insert _ _
  have hl : A.path A.l ∈ V := hA.symm ▸ hp
  have hr : A.path A.r ∈ V := mem_insert_of_mem _ (mem_insert _ _)
  apply odd_star_impossible hV hp (hA ▸ A.star_at_left hV hl hr ha)
  intro y hy hne
  have hy' : y ∈ ⋃ x ∈ I, U x := by rw [hI]; exact mem_univ _
  obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp hy'
  rcases hy' with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · have hs : {(B x).path (B x).l,(B x).path (B x).r} ⊆ V := by
      intro w hw
      exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨x,hx,hw⟩))
    exact (B x).star_at_interior hV (hs (mem_insert _ _)) (hs (by simp)) ht hy
  · have ht' : A.l < t := ht.1.lt_of_ne (fun he => hne (he ▸ hA))
    exact A.star_at_interior hV hl hr ⟨ht',ht.2⟩ hy

end CheegerColding.Parity