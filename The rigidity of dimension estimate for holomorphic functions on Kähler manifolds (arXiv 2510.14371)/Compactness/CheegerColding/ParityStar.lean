import CheegerColding.ParityEdge
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The two sides of a marked point

The finite vertex set includes both endpoints of each chosen
interval. Cutting at the nearest marked parameters produces the
entire set of incident edges.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity.IntervalChart

variable {X : Type*} [TopologicalSpace X] {V : Set X}
    (A : IntervalChart X) {t : ℝ}

theorem next_right (hV : V.Finite) (ht : t ∈ Ico A.l A.r) (hv : A.path A.r ∈ V) :
    ∃ b : ℝ, t < b ∧ b ≤ A.r ∧ A.path b ∈ V ∧ ∀ s ∈ Ioo t b, A.path s ∉ V := by
  let S := Ioc t A.r ∩ A.path ⁻¹' V
  have hf : S.Finite := hV.of_injOn (f := A.path) (s := S) (fun _ hx => hx.2)
    (A.inj.mono (show S ⊆ Icc A.l A.r from fun _ hx => ⟨ht.1.trans hx.1.1.le,hx.1.2⟩))
  obtain ⟨b,hb,hm⟩ := S.exists_min_image id hf ⟨A.r,⟨ht.2,le_rfl⟩,hv⟩
  exact ⟨b,hb.1.1,hb.1.2,hb.2,fun s hs h => hs.2.not_ge
    (hm s ⟨⟨hs.1,hs.2.le.trans hb.1.2⟩,h⟩)⟩

theorem next_left (hV : V.Finite) (ht : t ∈ Ioc A.l A.r) (hv : A.path A.l ∈ V) :
    ∃ a : ℝ, A.l ≤ a ∧ a < t ∧ A.path a ∈ V ∧ ∀ s ∈ Ioo a t, A.path s ∉ V := by
  let S := Ico A.l t ∩ A.path ⁻¹' V
  have hf : S.Finite := hV.of_injOn (f := A.path) (s := S) (fun _ hx => hx.2)
    (A.inj.mono (show S ⊆ Icc A.l A.r from fun _ hx => ⟨hx.1.1,hx.1.2.le.trans ht.2⟩))
  obtain ⟨a,ha,hm⟩ := S.exists_max_image id hf ⟨A.l,⟨le_rfl,ht.1⟩,hv⟩
  exact ⟨a,ha.1.1,ha.1.2,ha.2,fun s hs h => hs.1.not_ge
    (hm s ⟨⟨ha.1.1.trans hs.1.le,hs.2⟩,h⟩)⟩

variable [T2Space X]

theorem half_open (h : IsOpen (A.path '' Ico A.l A.r)) {b : ℝ} (hb : A.l < b) (hb' : b ≤ A.r) :
    IsOpen (A.path '' Ico A.l b) := by
  have he : A.path '' Ico A.l b = A.path '' Ico A.l A.r \ A.path '' Icc b A.r := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,⟨ht.1,ht.2.trans_le hb'⟩,rfl⟩,?_⟩
      rintro ⟨s,hs,he⟩
      exact ht.2.not_ge ((A.inj ⟨hb.le.trans hs.1,hs.2⟩ ⟨ht.1,ht.2.le.trans hb'⟩ he) ▸ hs.1)
    · rintro ⟨⟨t,ht,rfl⟩,hn⟩
      exact ⟨t,⟨ht.1,lt_of_not_ge fun h => hn ⟨t,⟨h,ht.2.le⟩,rfl⟩⟩,rfl⟩
  rw [he]
  exact h.sdiff (A.closed_subinterval hb.le le_rfl)

theorem star_at_left (hV : V.Finite) (hl : A.path A.l ∈ V) (hr : A.path A.r ∈ V)
    (h : IsOpen (A.path '' Ico A.l A.r)) : ∃ U, star V (A.path A.l) = {U} := by
  obtain ⟨b,hb,hb',hbv,hh⟩ := A.next_right hV ⟨le_rfl,A.lt⟩ hr
  have he := A.edge le_rfl hb' hb hl hbv hh
  refine ⟨A.path '' Ioo A.l b,Set.ext fun W => ⟨?_,?_⟩⟩
  · rintro ⟨hw,hc⟩
    obtain ⟨_,⟨s,hs,rfl⟩,hw'⟩ := mem_closure_iff_nhds.mp hc _
      ((A.half_open h hb hb').mem_nhds ⟨A.l,⟨le_rfl,hb⟩,rfl⟩)
    have hn : A.l ≠ s := fun eq => hw.avoids _ hw' (eq ▸ hl)
    exact mem_singleton_iff.mpr (hw.eq_of_meet he ⟨_,hw',s,⟨hs.1.lt_of_ne hn,hs.2⟩,rfl⟩)
  · rintro rfl
    refine ⟨he,?_⟩
    rw [A.closure_image le_rfl hb' hb]
    exact ⟨A.l,left_mem_Icc.mpr hb.le,rfl⟩

theorem star_at_interior (hV : V.Finite) (hl : A.path A.l ∈ V) (hr : A.path A.r ∈ V)
    (ht : t ∈ Ioo A.l A.r) (hv : A.path t ∈ V) :
    ∃ U W, U ≠ W ∧ star V (A.path t) = {U,W} := by
  obtain ⟨a,ha,hat,hav,h₁⟩ := A.next_left hV ⟨ht.1,ht.2.le⟩ hl
  obtain ⟨b,htb,hb,hbv,h₂⟩ := A.next_right hV ⟨ht.1.le,ht.2⟩ hr
  have he₁ := A.edge ha ht.2.le hat hav hv h₁
  have he₂ := A.edge ht.1.le hb htb hv hbv h₂
  refine ⟨A.path '' Ioo a t,A.path '' Ioo t b,?_,Set.ext fun W => ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨s,hs,hs'⟩ := exists_between hat
    obtain ⟨q,hq,heq⟩ := (show A.path s ∈ A.path '' Ioo t b by
      rw [← he]; exact ⟨s,⟨hs,hs'⟩,rfl⟩)
    have hx := A.inj ⟨ht.1.le.trans hq.1.le,hq.2.le.trans hb⟩
      ⟨ha.trans hs.le,hs'.le.trans ht.2.le⟩ heq
    exact (hs'.trans hq.1).ne hx.symm
  · rintro ⟨hw,hc⟩
    obtain ⟨_,⟨s,hs,rfl⟩,hw'⟩ := mem_closure_iff_nhds.mp hc _
      ((A.open_subinterval ha hb).mem_nhds ⟨t,⟨hat,htb⟩,rfl⟩)
    rcases lt_trichotomy s t with hst|rfl|hst
    · exact Or.inl (hw.eq_of_meet he₁ ⟨_,hw',s,⟨hs.1,hst⟩,rfl⟩)
    · exact (hw.avoids _ hw' hv).elim
    · exact Or.inr (hw.eq_of_meet he₂ ⟨_,hw',s,⟨hst,hs.2⟩,rfl⟩)
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl)
    · refine ⟨he₁,?_⟩
      rw [A.closure_image ha ht.2.le hat]
      exact ⟨t,right_mem_Icc.mpr hat.le,rfl⟩
    · refine ⟨he₂,?_⟩
      rw [A.closure_image ht.1.le hb htb]
      exact ⟨t,left_mem_Icc.mpr htb.le,rfl⟩

end CheegerColding.Parity.IntervalChart