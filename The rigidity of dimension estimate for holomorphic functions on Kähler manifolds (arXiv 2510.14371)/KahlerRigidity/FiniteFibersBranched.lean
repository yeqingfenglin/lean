import KahlerRigidity.FiniteFibersReduced

/-!
# A finite branched covering of the affine model

Local injectivity follows from the nonvanishing of the divided
differences. A closed map with constant finite fiber cardinality that
is locally injective is open and is a covering. This gives exactly k
sheets away from a single polynomial divisor.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

open MvPolynomial

local notation "A" => MvPolynomial (Fin n) ℂ

section Covering

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}

private theorem open_of_constant_card (hc : IsClosedMap f)
    (hi : IsLocallyInjective f)
    (hk : ∀ z, (f ⁻¹' {z}).Finite ∧ (f ⁻¹' {z}).ncard = k) : IsOpenMap f := by
  classical
  intro W hw
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let S := f ⁻¹' {f x}
  have hU (a : S) : ∃ U, IsOpen U ∧ a.val ∈ U ∧ InjOn f U ∧ (a.val = x → U ⊆ W) := by
    obtain ⟨U,ho,ha,h⟩ := hi a.val
    by_cases he : a.val = x
    · exact ⟨U∩W,ho.inter hw,⟨ha,by rwa [he]⟩,h.mono inter_subset_left,
        fun _ => inter_subset_right⟩
    · exact ⟨U,ho,ha,h,fun h => (he h).elim⟩
  choose U ho ha hu hsub using hU
  have h : ⋃ i, U i ∈ nhdsSet S :=
    (isOpen_iUnion ho).mem_nhdsSet.mpr fun a ha' => mem_iUnion.mpr ⟨⟨a,ha'⟩,ha _⟩
  obtain ⟨V,hV,hVU⟩ := isClosedMap_iff_comap_nhds_le.mp hc h
  filter_upwards [hV] with w hw'
  let T' := f ⁻¹' {w}
  have hmem (a : T') : ∃ i, a.val ∈ U i :=
    mem_iUnion.mp (hVU (show f a.val ∈ V from (show f a.val = w from a.2).symm ▸ hw'))
  choose j hj using hmem
  have hinj : Function.Injective j := by
    intro a b he
    apply Subtype.ext
    exact hu (j a) (hj a) (he.symm ▸ hj b) ((show f a.val = w from a.2).trans
      (show f b.val = w from b.2).symm)
  let := (hk w).1.fintype
  let := (hk (f x)).1.fintype
  have hcard : Fintype.card T' = Fintype.card S := by
    rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,(hk w).2,(hk (f x)).2]
  have hsurj : Function.Surjective j :=
    ((Fintype.bijective_iff_injective_and_card j).mpr ⟨hinj,hcard⟩).2
  obtain ⟨b,hb⟩ := hsurj ⟨x,rfl⟩
  exact ⟨b.val,hsub (j b) (congrArg Subtype.val hb) (hj b),b.2⟩

private theorem covering_of_constant_card [T2Space Y] (hp : IsProperMap f)
    (hi : IsLocallyInjective f)
    (hk : ∀ z, (f ⁻¹' {z}).Finite ∧ (f ⁻¹' {z}).ncard = k) : IsCoveringMap f := by
  have ho := open_of_constant_card hp.isClosedMap hi hk
  have hl : IsLocalHomeomorph f := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨U,hU,hx,h⟩ := hi x
    exact ⟨U,hU.mem_nhds hx,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hp.continuous.comp continuous_subtype_val) (Set.injOn_iff_injective.mp h)
      (ho.comp hU.isOpenMap_subtype_val)⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun z _ => (hk z).1) hl.isLocalHomeomorphOn

theorem covering_on_of_constant_card [T2Space Y]
    (hf : Continuous f) {V : Set Z} (ho : IsOpen V) (hp : IsProperMap (V.restrictPreimage f))
    (hi : ∀ a, f a ∈ V → ∃ U, IsOpen U ∧ a ∈ U ∧ InjOn f U)
    (hk : ∀ z ∈ V, (f ⁻¹' {z}).Finite ∧ (f ⁻¹' {z}).ncard = k) :
    IsCoveringMapOn f V := by
  apply IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ ho (ho.preimage hf)
  apply covering_of_constant_card (k := k) hp
  · intro a
    obtain ⟨U,hU,ha,h⟩ := hi a.val a.2
    refine ⟨Subtype.val ⁻¹' U,hU.preimage continuous_subtype_val,ha,?_⟩
    exact fun _ hx _ hy he => Subtype.ext (h hx hy (congrArg Subtype.val he))
  · intro z
    let g := V.restrictPreimage f
    have h : Subtype.val '' (g ⁻¹' {z}) = f ⁻¹' {z.val} := by
      ext a
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact congrArg Subtype.val (show g b = z from hb)
      · intro ha
        have he : f a = z.val := ha
        exact ⟨⟨a,show f a ∈ V from he.symm ▸ z.2⟩,Subtype.ext he,rfl⟩
    have hb := hk _ z.2
    rw [← h] at hb
    exact ⟨hb.1.of_finite_image Subtype.val_injective.injOn,
      Subtype.val_injective.injOn.ncard_image.symm.trans hb.2⟩

end Covering

variable (B : GrowthFieldGenerators n d p)

local notation "T" => (Fin n ⊕ Fin B.k)
local notation "A₂" => MvPolynomial T ℂ

namespace Equations

variable {B} (M : Equations B)

omit [IsManifold Iₙ 1 X] in
theorem locally_injective (a : B.affine) (hs : M.SimpleFiber (B.affineProjection a)) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ InjOn B.affineProjection U := by
  let F (i : Fin B.k) (b : B.affine × B.affine) :=
    (B.affineProjection b.1,b.1.val.2 i,b.2.val.2 i)
  have h (i) : Continuous (F i) := by
    have he : Continuous fun a : B.affine => a.val.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact (B.affineProjection_continuous.comp continuous_fst).prodMk
      ((he.comp continuous_fst).prodMk (he.comp continuous_snd))
  have he : ∀ᶠ b : B.affine × B.affine in 𝓝 (a,a), ∀ i,
      diffQuot (M.coeff i) (B.affineProjection b.1) (b.1.val.2 i) (b.2.val.2 i) ≠ 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    exact (((continuous_diffQuot (M.coeff i)).comp (h i)).continuousAt).eventually_ne (hs a rfl i)
  obtain ⟨U,hU,V,hV,hn⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨W,hW,ho,ha⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨W,ho,ha,?_⟩
  intro x hx y hy hxy
  refine Subtype.ext (Prod.ext hxy (funext fun i => ?_))
  have hne := hn (show (x,y) ∈ U ×ˢ V from ⟨(hW hx).1,(hW hy).2⟩) i
  have h1 : relation (M.coeff i) (B.affineProjection x) (x.val.2 i) = 0 :=
    M.affine_subset x.2 i
  have h2 : relation (M.coeff i) (B.affineProjection x) (y.val.2 i) = 0 :=
    hxy.symm ▸ M.affine_subset y.2 i
  have hm := diffQuot_mul (M.coeff i) (B.affineProjection x) (x.val.2 i) (y.val.2 i)
  rw [h1,h2,sub_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hne)

end Equations

open private proper_restrict from KahlerRigidity.FiniteCoordinates

/-- The whole irreducible affine model has a finite covering projection
of degree exactly the rank of the chosen rational basis off a divisor. -/
theorem affine_covering [ConnectedSpace X] :
    ∃ H : A, H ≠ 0 ∧
      IsProperMap ({z | eval z H ≠ 0}.restrictPreimage B.affineProjection) ∧
      IsCoveringMapOn B.affineProjection {z | eval z H ≠ 0} ∧
      ∀ z, eval z H ≠ 0 → (B.affineProjection ⁻¹' {z}).Finite ∧
        (B.affineProjection ⁻¹' {z}).ncard = B.k := by
  obtain ⟨M⟩ := B.equations_nonempty
  obtain ⟨H,hH,h⟩ := M.simple_fiber_divisor
  have ho : IsOpen {z | eval z H ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hp : IsProperMap ({z | eval z H ≠ 0}.restrictPreimage B.affineProjection) :=
    proper_restrict B.affineProjection_continuous ho
      (fun _ hk hs => B.affine_compact hk fun _ hz => (h _ (hs hz)).1)
  have hc (z) (hz : eval z H ≠ 0) : (B.affineProjection ⁻¹' {z}).Finite ∧
      (B.affineProjection ⁻¹' {z}).ncard = B.k :=
    ⟨(B.affine_finite_fiber (h z hz).1).1,M.card_fiber (h z hz).1 (h z hz).2.2⟩
  exact ⟨H,hH,hp,covering_on_of_constant_card B.affineProjection_continuous ho hp
    (fun a ha => M.locally_injective a (h _ ha).2.2) hc,hc⟩

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
