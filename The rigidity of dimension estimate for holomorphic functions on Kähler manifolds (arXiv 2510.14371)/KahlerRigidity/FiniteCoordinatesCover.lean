import KahlerRigidity.CheegerColding.ProperCoordinates

/-!
# Finite sheets over open sets

Continuous disjoint sections exhausting each fiber give an honest covering,
including the case of no sheets. Finiteness handles closedness of the
trivialization and properness over compact subsets of the covering locus.
-/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KahlerRigidity.CheegerColding

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y]
  {P : Y → Z} {k : ℕ}

/-- A finite list of disjoint sections parametrizes a covering. -/
theorem evenlyCovered_of_finite_sections
    (hP : Continuous P) {U : Set Z} (hU : IsOpen U)
    (s : Fin k → Z → Y) (hs : ∀ i, ContinuousOn (s i) U)
    (hr : ∀ z ∈ U, ∀ i, P (s i z) = z)
    (hi : ∀ z ∈ U, Function.Injective (fun i => s i z))
    (he : ∀ y, P y ∈ U → ∃ i, y = s i (P y)) (z : Z) (hz : z ∈ U) :
    IsEvenlyCovered P z (Fin k) := by
  let π : P ⁻¹' U → U := fun y => ⟨P y, y.2⟩
  have hπ : Continuous π := (hP.comp continuous_subtype_val).subtype_mk _
  let T : U × Fin k → P ⁻¹' U :=
    fun a => ⟨s a.2 a.1, show P (s a.2 a.1) ∈ U from (hr a.1 a.1.2 a.2).symm ▸ a.1.2⟩
  have ht : Continuous T := by
    refine continuous_prod_of_discrete_right.mpr fun i => ?_
    exact (continuousOn_iff_continuous_domRestrict.mp (hs i)).subtype_mk _
  have hp (a : U × Fin k) : π (T a) = a.1 := Subtype.ext (hr _ a.1.2 _)
  have hb : Function.Bijective T := by
    constructor
    · rintro ⟨u,i⟩ ⟨v,j⟩ h
      have huv : u = v := (hp (u,i)).symm.trans ((congrArg π h).trans (hp (v,j)))
      subst v
      exact Prod.ext rfl (hi u u.2 (congrArg Subtype.val h))
    · intro y
      obtain ⟨i,hi'⟩ := he y y.2
      exact ⟨(π y,i),Subtype.ext hi'.symm⟩
  have hc : IsClosedMap T := by
    intro A hA
    have eq : T '' A = ⋃ i : Fin k, {y | (π y,i) ∈ A} ∩ {y | T (π y,i) = y} := by
      ext y
      constructor
      · rintro ⟨⟨u,i⟩,hu,rfl⟩
        exact mem_iUnion.mpr ⟨i,by simpa only [mem_inter_iff, mem_ofPred_eq, hp, and_true]⟩
      · intro h
        obtain ⟨i,h1,h2⟩ := mem_iUnion.mp h
        exact ⟨(π y,i),h1,h2⟩
    rw [eq]
    refine isClosed_iUnion_of_finite fun i => ?_
    have hpi := hπ.prodMk (continuous_const (y := i))
    exact (hA.preimage hpi).inter (isClosed_eq (ht.comp hpi) continuous_id)
  let e := (Equiv.ofBijective T hb).toHomeomorphOfContinuousClosed ht hc
  refine ⟨inferInstance,U,hz,hU,hU.preimage hP,e.symm,?_⟩
  intro y
  have h : π (e (e.symm y)) = (e.symm y).1 := hp (e.symm y)
  rw [e.apply_symm_apply] at h
  exact congrArg Subtype.val h.symm

/-- Finite local sections with a uniform sheet bound. The sheet number
can be zero on components disjoint from the image. -/
def FiniteSectionsOn (P : Y → Z) (V : Set Z) (N : ℕ) : Prop :=
  ∀ z ∈ V, ∃ U : Set Z, z ∈ U ∧ IsOpen U ∧ ∃ r ≤ N, ∃ s : Fin r → Z → Y,
    (∀ i, ContinuousOn (s i) U) ∧
    (∀ w ∈ U, ∀ i, P (s i w) = w) ∧
    (∀ w ∈ U, Function.Injective (fun i => s i w)) ∧
    ∀ y, P y ∈ U → ∃ i, y = s i (P y)

namespace FiniteSectionsOn

variable {V : Set Z} {N : ℕ} (h : FiniteSectionsOn P V N)

include h

theorem evenlyCovered (hc : Continuous P) (z : Z) (hz : z ∈ V) :
    ∃ r ≤ N, IsEvenlyCovered P z (Fin r) := by
  obtain ⟨U,hu,ho,r,hr,s,hs,hp,hi,he⟩ := h z hz
  exact ⟨r,hr,evenlyCovered_of_finite_sections hc ho s hs hp hi he z hu⟩

theorem covering (hc : Continuous P) : IsCoveringMapOn P V := by
  intro z hz
  obtain ⟨_,_,he⟩ := h.evenlyCovered hc z hz
  exact he.to_isEvenlyCovered_preimage

theorem fiber (hc : Continuous P) (z : Z) (hz : z ∈ V) :
    (P ⁻¹' {z}).Finite ∧ (P ⁻¹' {z}).ncard ≤ N := by
  obtain ⟨r,hr,he⟩ := h.evenlyCovered hc z hz
  have hfin : Finite (P ⁻¹' {z}) := Finite.of_equiv (Fin r) he.fiberHomeomorph.toEquiv
  refine ⟨Set.finite_coe_iff.mp hfin,?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr he.fiberHomeomorph.toEquiv, Nat.card_fin]
  exact hr

omit [T2Space Y] in
theorem compact_preimage [LocallyCompactSpace Z] [T2Space Z] (hc : Continuous P)
    {K : Set Z} (hk : IsCompact K) (hkv : K ⊆ V) : IsCompact (P ⁻¹' K) := by
  have local_compact (z : K) : ∃ L : Set Z, z.val ∈ interior L ∧ IsCompact (P ⁻¹' L) := by
    obtain ⟨U,hu,ho,r,_,s,hs,hp,_,he⟩ := h z (hkv z.2)
    obtain ⟨L,hl,hz,hlu⟩ := exists_compact_subset ho hu
    refine ⟨L,hz,?_⟩
    have eq : P ⁻¹' L = ⋃ i, s i '' L := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := he y (hlu hy)
        exact mem_iUnion.mpr ⟨i,P y,hy,hi.symm⟩
      · intro hy
        obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hy
        rwa [mem_preimage,hp _ (hlu hw)]
    rw [eq]
    exact isCompact_iUnion fun i => hl.image_of_continuousOn ((hs i).mono hlu)
  choose L hz hl using local_compact
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun z => interior (L z))
    (fun _ => isOpen_interior) (fun z h => mem_iUnion.mpr ⟨⟨z,h⟩,hz _⟩)
  have hm : IsCompact (⋃ i ∈ t, P ⁻¹' L i) :=
    t.finite_toSet.isCompact_biUnion (fun i _ => hl i)
  apply hm.of_isClosed_subset (hk.isClosed.preimage hc)
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hit,hyi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hit,show P y ∈ L i from interior_subset hyi⟩⟩

end FiniteSectionsOn

end KahlerRigidity.CheegerColding
