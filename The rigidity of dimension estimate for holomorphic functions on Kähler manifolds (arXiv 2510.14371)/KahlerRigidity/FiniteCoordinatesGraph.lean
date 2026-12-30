import KahlerRigidity.FiniteCoordinatesBranches

/-!
# Finite covering by the joint value set

Over an open dense subset of the target the joint values, even after
taking their closure, form a finite covering with holomorphic sheets.
The projection is proper over compact subsets of this open set.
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

variable (B : GrowthFieldGenerators n d p)

/-- Joint evaluation of the basic tuple and the extra generators. -/
def graphMap (x : X) : E × (Fin B.k → ℂ) := (B.f x, B.extra x)

omit [IsManifold Iₙ 1 X] in
theorem graphMap_continuous : Continuous B.graphMap :=
  (differentiable_of_coordinates B.coordinates).continuous.prodMk B.continuous_extra

/-- The closed joint value set. -/
def hull : Set (E × (Fin B.k → ℂ)) := closure (range B.graphMap)

/-- Projection from the closed joint value set to the basic tuple. -/
def projection (a : B.hull) : E := a.val.1

/-- Evaluation as a map to the closed joint value set. -/
def point (x : X) : B.hull := ⟨B.graphMap x,subset_closure (mem_range_self _)⟩

omit [IsManifold Iₙ 1 X] in
theorem point_continuous : Continuous B.point := B.graphMap_continuous.subtype_mk _

omit [IsManifold Iₙ 1 X] in
theorem projection_continuous : Continuous B.projection :=
  continuous_fst.comp continuous_subtype_val

omit [IsManifold Iₙ 1 X] in
theorem Branches.exhaust_hull {U : Set E} (ho : IsOpen U)
    {s : Fin k → E → X} (h : B.Branches U s) (a : B.hull) (ha : B.projection a ∈ U) :
    ∃ i, a = B.point (s i (B.projection a)) := by
  by_contra! hn
  let A := E × (Fin B.k → ℂ)
  have hne : ∀ᶠ y : A in 𝓝 a.val, ∀ i, y ≠ B.graphMap (s i y.1) := by
    refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun y : A => B.graphMap (s i y.1)) a.val :=
      B.graphMap_continuous.continuousAt.comp
        ((h.1 i a.val.1 ha).continuousAt.comp (x := a.val) continuousAt_fst)
    have ne : a.val ≠ B.graphMap (s i a.val.1) := fun he => hn i (Subtype.ext he)
    exact (continuousAt_id.sub hc).eventually_ne (sub_ne_zero.mpr ne) |>.mono
      fun _ hy => sub_ne_zero.mp hy
  have hh : a.val ∈ closure (range B.graphMap) := a.2
  obtain ⟨y,⟨hy,hny⟩,x,rfl⟩ := mem_closure_iff_nhds.mp hh _
    (inter_mem ((show ContinuousAt (Prod.fst : A → E) a.val from continuousAt_fst).preimage_mem_nhds (ho.mem_nhds ha)) hne)
  obtain ⟨i,hi⟩ := h.2.2.2.2 x hy
  apply hny i
  exact Prod.ext (h.2.1 _ hy i).symm (funext fun t => hi _ _ (B.growth t))

omit [IsManifold Iₙ 1 X] in
theorem finite_sections_hull : FiniteSectionsOn B.projection B.sheetLocus (d^n) := by
  rintro z ⟨U,hu,ho,r,hr,s,hs⟩
  refine ⟨U,hu,ho,r,hr,fun i => B.point ∘ s i,?_,hs.2.1,?_,Branches.exhaust_hull B ho hs⟩
  · exact fun i w hw =>
      (B.point_continuous.continuousAt.comp (hs.1 i w hw).continuousAt).continuousWithinAt
  · intro w hw i j he
    exact hs.2.2.2.1 w hw (congrArg (fun a : B.hull => a.val.2) he)

omit [IsManifold Iₙ 1 X] in
theorem hull_realized (a : B.hull) (ha : B.projection a ∈ B.sheetLocus) :
    ∃ x, x ∈ HolomorphicImage.regular B.f ∧ a = B.point x := by
  obtain ⟨U,hu,ho,r,_,s,hs⟩ := ha
  obtain ⟨i,hi⟩ := Branches.exhaust_hull B ho hs a hu
  exact ⟨_,hs.2.2.1 _ hu i,hi⟩

omit [IsManifold Iₙ 1 X] in
theorem all_orders {x y : X} (hx : B.f x ∈ B.sheetLocus) :
    B.graphMap x = B.graphMap y ↔ SameValues n p x y := by
  constructor
  · intro he
    have hf : B.f x = B.f y := congrArg Prod.fst he
    have hu : B.extra x = B.extra y := congrArg Prod.snd he
    obtain ⟨U,hx',_,r,_,s,hs⟩ := hx
    obtain ⟨i,hxi⟩ := hs.2.2.2.2 x hx'
    obtain ⟨j,hyj⟩ := hs.2.2.2.2 y (hf ▸ hx')
    rw [← hf] at hyj
    have hij : i = j := by
      apply hs.2.2.2.1 _ hx'
      exact funext fun t => (hxi _ _ (B.growth t)).symm.trans
        ((congrFun hu t).trans (hyj _ _ (B.growth t)))
    subst j
    exact fun l v hv => (hxi l v hv).trans (hyj l v hv).symm
  · intro he
    exact Prod.ext (funext fun i => he _ _ (B.coordinates i))
      (funext fun i => he _ _ (B.growth i))

omit [IsManifold Iₙ 1 X] in
theorem covering_hull : IsCoveringMapOn B.projection B.sheetLocus :=
  B.finite_sections_hull.covering B.projection_continuous

omit [IsManifold Iₙ 1 X] in
theorem compact_hull {K : Set E} (hk : IsCompact K) (hs : K ⊆ B.sheetLocus) :
    IsCompact (B.projection ⁻¹' K) :=
  B.finite_sections_hull.compact_preimage B.projection_continuous hk hs

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
