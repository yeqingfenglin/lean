import KahlerRigidity.CurveUniformizationProper
import KahlerRigidity.CoverLift
import KahlerRigidity.CheegerColding.ProperCoordinates
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Finite holomorphic maps at the third dimension threshold

The scalar estimate yields a surjective proper holomorphic map to the plane
and controls the number of sheets of the universal cover. Everywhere-regular
functions of arbitrary polynomial growth already give global coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ} {f : X → ℂ}

omit [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X] in
theorem curve_function_of_threshold
    (hsize : N₃ 1 d + 1 ≤ Module.finrank ℂ (O 1 q d)) :
    ∃ f : X → ℂ, f ∈ O 1 q d ∧ ∃ x y, f x ≠ f y := by
  by_contra! h
  let E : O 1 q d →ₗ[ℂ] ℂ :=
    { toFun f := f.val q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro f he
    exact Subtype.ext (funext fun x => (h _ f.property x q).trans he)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hh
  simp [N₃] at hsize
  omega

omit [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X] in
/-- The universal covering has at most as many sheets as the growth
order. This conclusion does not assume a result on surface topology. -/
theorem curve_lift_bound (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) (L : KahlerLift 1 K) :
    IsProperMap L.proj ∧
      ∀ x, {y | L.proj y = x}.Finite ∧ {y | L.proj y = x}.ncard ≤ d := by
  have hh : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f := hf.1
  obtain ⟨p,rfl⟩ := L.onto q
  have hf' : f ∘ L.proj ∈ O 1 p d := mem_growthSpace.mpr
    ⟨hh.comp (L.complex.mdifferentiable one_ne_zero),
     HasGrowth.pullback hf.2 rfl ((L.distance_lifting hc hd).1 p)⟩
  obtain ⟨x,y,hxy⟩ := hne
  obtain ⟨x',rfl⟩ := L.onto x
  obtain ⟨y',rfl⟩ := L.onto y
  have hne' : ∃ x y, (f ∘ L.proj) x ≠ (f ∘ L.proj) y := ⟨x',y',hxy⟩
  constructor
  · have hp := L.structureJ.curve_proper L.compatible L.complete L.intrinsic
      (L.nonnegative hb) hf' hne'
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨L.cover.continuous,fun s hs => ?_⟩
    exact (hp.isCompact_preimage (hs.image hh.continuous)).of_isClosed_subset
      (hs.isClosed.preimage L.cover.continuous)
      (fun z hz => mem_image_of_mem f hz)
  intro x
  obtain ⟨hfin,hcard⟩ := L.structureJ.curve_fiber_bound L.compatible L.complete L.intrinsic
    (L.nonnegative hb) hf' hne' (f x)
  have hsub : {y | L.proj y = x} ⊆ {y | (f ∘ L.proj) y = f x} :=
    fun _ he => congrArg f he
  exact ⟨hfin.subset hsub,(Set.ncard_le_ncard hsub hfin).trans hcard⟩

theorem curve_open (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) : IsOpenMap f := by
  have hh : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f := hf.1
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  let e := chartAt (Fin 1 → ℂ) x
  let F := f ∘ e.symm
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : F (e x) = f x := congrArg f (e.left_inv hx)
  have hF : DifferentiableOn ℂ F e.target := fun y hy =>
    ((hh _).comp y (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin 1 → ℂ))
      (e := e) (chart_mem_atlas _ _) hy)).differentiableAt.differentiableWithinAt
  have ha' := Liu.analytic_of_differentiableOn e.open_target hF (e x) (e.map_source hx)
  rcases ha'.eventually_constant_or_nhds_le_map_nhds with h|h
  · have hfin := (K.curve_fiber_bound ha hc hd hb hf hne (f x)).1.image e
    have hm : e '' {y | f y = f x} ∈ 𝓝 (e x) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx),h] with y hy hy'
      exact ⟨e.symm y,hy'.trans he,e.right_inv hy⟩
    let S := e '' {y | f y = f x}
    have hn : (S \ {e x})ᶜ ∈ 𝓝 (e x) :=
      hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨z,hz,hm',hn'⟩ := (eventually_mem_nhdsWithin (s:={e x}ᶜ) (a:=e x) |>.and
      (eventually_nhdsWithin_of_eventually_nhds (inter_mem hm hn))).exists
    exact (hn' ⟨hm',hz⟩).elim
  · rw [← he]
    have hc' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact h.trans (by unfold F; rw [← Filter.map_map]; exact map_mono hc')

/-- The nonempty image is both open and closed. -/
theorem curve_surjective (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) : Function.Surjective f := by
  have h : IsClopen (range f) :=
    ⟨(K.curve_proper ha hc hd hb hf hne).isClosedMap.isClosed_range,
      (K.curve_open ha hc hd hb hf hne).isOpen_range⟩
  exact Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))

/-- At the third threshold a curve admits a finite proper holomorphic
map onto the whole complex plane. The same conclusion holds on its
universal cover, whose projection is itself proper and finite. -/
theorem curve_finite_map (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hsize : N₃ 1 d + 1 ≤ Module.finrank ℂ (O 1 q d)) :
    (∃ f : X → ℂ, f ∈ O 1 q d ∧ IsProperMap f ∧ IsOpenMap f ∧ Function.Surjective f ∧
      ∀ a, {x | f x = a}.Finite ∧ {x | f x = a}.ncard ≤ d) ∧
    (∃ L : KahlerLift 1 K, IsProperMap L.proj ∧
      ∀ x, {y | L.proj y = x}.Finite ∧ {y | L.proj y = x}.ncard ≤ d) := by
  obtain ⟨f,hf,hne⟩ := curve_function_of_threshold hsize
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  exact ⟨⟨f,hf,K.curve_proper ha hc hd hb hf hne,K.curve_open ha hc hd hb hf hne,
    K.curve_surjective ha hc hd hb hf hne,K.curve_fiber_bound ha hc hd hb hf hne⟩,
    ⟨L,K.curve_lift_bound hc hd hb hf hne L⟩⟩

local notation "E" => (Fin 1 → ℂ)

/-- In the absence of ramification a single nonconstant polynomial
growth function gives global coordinates at every finite order. -/
theorem curve_uniformization_of_regular (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y)
    (hreg : ∀ x, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x).IsInvertible) :
    BiholomorphicToSpace 1 X := by
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have hh : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f := hf.1
  have he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) e := e.differentiable.mdifferentiable
  apply biholomorphic_of_proper_regular (he.comp hh)
    (e.toHomeomorph.isProperMap.comp (K.curve_proper ha hc hd hb hf hne))
  intro x
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (e ∘ f) x).IsInvertible
  rw [mfderiv_comp _ (he _) (hh x),mfderiv_eq_fderiv,e.fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨e,rfl⟩ (hreg x)

end KahlerRigidity.Liu.ParallelComplexStructure
