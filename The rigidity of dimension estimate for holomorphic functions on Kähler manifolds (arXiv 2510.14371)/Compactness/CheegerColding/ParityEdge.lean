import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Edges in a compact one-dimensional space

An edge is an open connected piece whose only two boundary points
are vertices. Distinct edges whose interiors avoid the vertex set
cannot overlap. This argument uses no choice of orientation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

variable {X : Type*} [TopologicalSpace X] {V U W : Set X}

structure Edge (V U : Set X) : Prop where
  connected : IsPreconnected U
  opened : IsOpen U
  avoids : ∀ x ∈ U, x ∉ V
  ends : ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ closure U \ U = {a,b}

def star (V : Set X) (x : X) := {U | Edge V U ∧ x ∈ closure U}

theorem Edge.boundary (h : Edge V U) : closure U \ U ⊆ V := by
  obtain ⟨a,ha,b,hb,_,he⟩ := h.ends
  rw [he]
  exact insert_subset ha (singleton_subset_iff.mpr hb)

theorem Edge.subset_of_meet (h : Edge V U) (g : Edge V W) (hi : (U ∩ W).Nonempty) :
    U ⊆ W := by
  apply h.connected.subset_of_closure_inter_subset g.opened hi
  rintro x ⟨hx,hx'⟩
  exact Classical.byContradiction fun hn => h.avoids _ hx' (g.boundary ⟨hx,hn⟩)

theorem Edge.eq_of_meet (h : Edge V U) (g : Edge V W) (hi : (U ∩ W).Nonempty) : U = W :=
  (h.subset_of_meet g hi).antisymm (g.subset_of_meet h (inter_comm U W ▸ hi))

structure IntervalChart (X : Type*) [TopologicalSpace X] where
  l : ℝ
  r : ℝ
  lt : l < r
  path : ℝ → X
  inj : InjOn path (Icc l r)
  cont : ContinuousOn path (Icc l r)
  opened : IsOpen (path '' Ioo l r)

namespace IntervalChart

variable [T2Space X] (A : IntervalChart X) {a b : ℝ}

theorem closed_subinterval (ha : A.l ≤ a) (hb : b ≤ A.r) : IsClosed (A.path '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc ha hb))).isClosed

theorem open_subinterval (ha : A.l ≤ a) (hb : b ≤ A.r) : IsOpen (A.path '' Ioo a b) := by
  have he : A.path '' Ioo a b =
      A.path '' Ioo A.l A.r \ (A.path '' Icc A.l a ∪ A.path '' Icc b A.r) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' : t ∈ Ioo A.l A.r := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
      refine ⟨⟨t,ht',rfl⟩,?_⟩
      rintro (⟨s,hs,he⟩|⟨s,hs,he⟩)
      · have hst := A.inj ⟨hs.1,hs.2.trans ((ht.1.trans ht.2).le.trans hb)⟩
          (Ioo_subset_Icc_self ht') he
        exact ht.1.not_ge (hst ▸ hs.2)
      · have hst := A.inj ⟨(ha.trans (ht.1.trans ht.2).le).trans hs.1,hs.2⟩
          (Ioo_subset_Icc_self ht') he
        exact ht.2.not_ge (hst ▸ hs.1)
    · rintro ⟨⟨t,ht,rfl⟩,hn⟩
      exact ⟨t,⟨lt_of_not_ge (fun h => hn (Or.inl ⟨t,⟨ht.1.le,h⟩,rfl⟩)),
        lt_of_not_ge (fun h => hn (Or.inr ⟨t,⟨h,ht.2.le⟩,rfl⟩))⟩,rfl⟩
  by_cases hab : a < b
  · rw [he]
    exact A.opened.sdiff ((A.closed_subinterval le_rfl (hab.le.trans hb)).union
      (A.closed_subinterval (ha.trans hab.le) le_rfl))
  simp [Ioo_eq_empty hab]

theorem closure_image (ha : A.l ≤ a) (hb : b ≤ A.r) (hab : a < b) :
    closure (A.path '' Ioo a b) = A.path '' Icc a b := by
  refine (closure_minimal (image_mono Ioo_subset_Icc_self) (A.closed_subinterval ha hb)).antisymm ?_
  rw [← closure_Ioo hab.ne]
  exact ContinuousOn.image_closure (A.cont.mono (by rw [closure_Ioo hab.ne]; exact Icc_subset_Icc ha hb))

theorem edge (ha : A.l ≤ a) (hb : b ≤ A.r) (hab : a < b)
    (hla : A.path a ∈ V) (hrb : A.path b ∈ V)
    (hmiss : ∀ t ∈ Ioo a b, A.path t ∉ V) : Edge V (A.path '' Ioo a b) := by
  have hin := Icc_subset_Icc ha hb
  have ha' : a ∈ Icc A.l A.r := hin (left_mem_Icc.mpr hab.le)
  have hb' : b ∈ Icc A.l A.r := hin (right_mem_Icc.mpr hab.le)
  refine ⟨isPreconnected_Ioo.image _ (A.cont.mono (Ioo_subset_Icc_self.trans hin)),
    A.open_subinterval ha hb,?_,_,hla,_,hrb,fun he => hab.ne (A.inj ha' hb' he),?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact hmiss t ht
  rw [A.closure_image ha hb hab]
  ext x
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    rcases ht.1.eq_or_lt with he|hl
    · exact Or.inl (congrArg A.path he.symm)
    rcases ht.2.eq_or_lt with he|hr
    · exact Or.inr (congrArg A.path he)
    exact (hn ⟨t,⟨hl,hr⟩,rfl⟩).elim
  · rintro (rfl|hx)
    · exact ⟨⟨a,left_mem_Icc.mpr hab.le,rfl⟩,by
        rintro ⟨t,ht,he⟩; exact hmiss t ht (he.symm ▸ hla)⟩
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨⟨b,right_mem_Icc.mpr hab.le,rfl⟩,by
      rintro ⟨t,ht,he⟩; exact hmiss t ht (he.symm ▸ hrb)⟩

end IntervalChart
end CheegerColding.Parity