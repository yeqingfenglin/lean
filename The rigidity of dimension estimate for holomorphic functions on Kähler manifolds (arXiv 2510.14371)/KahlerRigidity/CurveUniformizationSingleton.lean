import KahlerRigidity.CurveUniformizationQuadratic

/-!
# Uniformization from a singleton fiber at any growth order

An open proper holomorphic map with a simple singleton fiber has only
simple singleton fibers. Indeed, two distinct preimages persist by
openness, and a critical point forces multiple nearby sheets. On a simply
connected curve, extracting roots at a singleton fiber strictly decreases
the valence until this unramified case is reached.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.Curve
open KahlerRigidity.CheegerColding

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] [IsManifold I₁ 1 X]
    {x : X} {f : X → ℂ}

/-- Regular values having just one preimage. -/
def simpleValues (f : X → ℂ) :=
  {a | {x | f x = a}.Subsingleton ∧ ∀ x, f x = a → mfderiv I₁ Iℂ f x ≠ 0}

private theorem regular_local (hf : MDifferentiable I₁ Iℂ f)
    (hx : mfderiv I₁ Iℂ f x ≠ 0) :
    ∃ U ∈ 𝓝 x, InjOn f U ∧ ∀ y ∈ U, mfderiv I₁ Iℂ f y ≠ 0 := by
  let L := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have hL := L.differentiable.mdifferentiable
  let F := L ∘ f
  have hreg : x ∈ HolomorphicImage.regular F := by
    change (mfderiv I₁ I₁ (L ∘ f) x).IsInvertible
    rw [mfderiv_comp _ (hL _) (hf x),mfderiv_eq_fderiv,L.fderiv]
    exact ContinuousLinearMap.IsInvertible.comp ⟨L,rfl⟩ (regular_of_derivative_ne_zero hx)
  obtain ⟨U,hU,he,-⟩ := inverse_branch_of_regular (hL.comp hf) hreg
  refine ⟨U.source ∩ HolomorphicImage.regular F,inter_mem (U.open_source.mem_nhds hU)
    ((HolomorphicImage.regular_open (hL.comp hf)).mem_nhds hreg),?_,?_⟩
  · intro y hy z hz hyz
    exact U.injOn hy.1 hz.1 ((he hy.1).symm.trans ((congrArg L hyz).trans (he hz.1)))
  intro z hz hc
  have h : (mfderiv I₁ I₁ (L ∘ f) z).IsInvertible := hz.2
  rw [mfderiv_comp _ (hL _) (hf z),hc,ContinuousLinearMap.comp_zero] at h
  have ht := h.injective (a₁:=(0:E₁)) (a₂:=(1:E₁)) rfl
  exact (zero_ne_one : (0:E₁) ≠ 1) ht

theorem simpleValues_open (hf : MDifferentiable I₁ Iℂ f)
    (hp : IsProperMap f) (hs : Function.Surjective f) : IsOpen (simpleValues f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨U,hU,hi,hr⟩ := regular_local hf (ha.2 x rfl)
  have hm : ∀ᶠ y in 𝓝 (f x), ∀ z ∈ f ⁻¹' {y}, z ∈ U := by
    apply hp.isClosedMap.eventually_nhds_fiber
    intro z hz
    rw [ha.1 (show z ∈ {w | f w = f x} from hz) (show x ∈ {w | f w = f x} from rfl)]
    exact hU
  filter_upwards [hm] with y hy
  exact ⟨fun a ha b hb => hi (hy _ ha) (hy _ hb) (ha.trans hb.symm),
    fun w hw => hr w (hy _ hw)⟩

theorem simpleValues_closed (hf : MDifferentiable I₁ Iℂ f) (ho : IsOpenMap f) :
    IsClosed (simpleValues f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  by_cases h : {x | f x = a}.Subsingleton
  · obtain ⟨x,rfl,hx⟩ : ∃ x, f x = a ∧ mfderiv I₁ Iℂ f x = 0 := by
      by_contra! h'
      exact ha ⟨h,h'⟩
    obtain ⟨m,r,hm,hop,hr⟩ := critical_power hf ho hx
    have hpos : 0 < m := by omega
    let P := fun z : ℂ => f x + z ^ m
    have hp : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_id.pow _)
    have hz : P 0 = f x := by simp [P,zero_pow hpos.ne']
    have hm' : 𝓝 (f x) ≤ map P (𝓝 0) := by
      rw [← hz]
      refine hp.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun he => ?_)
      obtain ⟨z,hz',he'⟩ := (eventually_mem_nhdsWithin (a:=(0:ℂ)) (s:={0}ᶜ) |>.and
        (eventually_nhdsWithin_of_eventually_nhds he)).exists
      exact pow_ne_zero m (show z ≠ 0 from hz') (by
        change f x + z^m = f x + 0^m at he'
        simpa [zero_pow hpos.ne'] using he')
    apply hm'
    apply mem_map.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp
      (nearby_sheets hpos hop (hr.mono fun _ hh => hh.1) univ_mem)] with t ht
    by_cases ht' : t = 0
    · subst t
      exact fun h' => ha (hz ▸ h')
    obtain ⟨Y,-,hY,hc⟩ := ht ht'
    intro he
    have hss : Y.Subsingleton := fun _ hy _ hz => he.1 (hY hy) (hY hz)
    let _ : Finite Y := hss.finite.to_subtype
    have hy := Set.ncard_le_one_iff_subsingleton.mpr hss
    omega
  unfold Set.Subsingleton at h
  push Not at h
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  obtain ⟨U,V,hU,hV,hdis⟩ := t2_separation_nhds hxy
  change f x = a at hx
  change f y = a at hy
  filter_upwards [hx ▸ ho.image_mem_nhds hU, hy ▸ ho.image_mem_nhds hV] with b hb hb'
  obtain ⟨z,hz,hfz⟩ := hb
  obtain ⟨w,hw,hfw⟩ := hb'
  exact fun he => disjoint_left.mp hdis hz ((he.1 hfz hfw).symm ▸ hw)

/-- A proper scalar map with one simple fiber is a global coordinate.
The set of simple values is clopen by the local power representation. -/
theorem biholomorphic_of_simple_fiber [ConnectedSpace X]
    (hf : MDifferentiable I₁ Iℂ f) (hp : IsProperMap f) (hs : Function.Surjective f)
    (ho : IsOpenMap f) (hx : mfderiv I₁ Iℂ f x ≠ 0)
    (hu : ∀ z, f z = f x → z = x) : BiholomorphicToSpace 1 X := by
  have he : simpleValues f = univ :=
    IsClopen.eq_univ ⟨simpleValues_closed hf ho,simpleValues_open hf hp hs⟩
      ⟨f x, (fun y hy z hz => (hu y hy).trans (hu z hz).symm),
        (fun y hy => by rw [hu y hy]; exact hx)⟩
  let L := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have hL := L.differentiable.mdifferentiable
  apply biholomorphic_of_proper_regular (hL.comp hf) (L.toHomeomorph.isProperMap.comp hp)
  intro z
  have hr : f z ∈ simpleValues f := he.symm ▸ mem_univ _
  change (mfderiv I₁ I₁ (L ∘ f) z).IsInvertible
  rw [mfderiv_comp _ (hL _) (hf z),mfderiv_eq_fderiv,L.fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨L,rfl⟩
    (regular_of_derivative_ne_zero (hr.2 z rfl))

end KahlerRigidity.Liu.Curve

namespace KahlerRigidity.Liu.ParallelComplexStructure

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace E₁ X] [IsManifold I₁ 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q x : X} {d : ℕ} {f : X → ℂ}

omit [SimplyConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [IsManifold I₁ 1 X] in
private theorem root_same_growth (hf : f ∈ O 1 q d)
    {u : X → ℂ} {m : ℕ} (hm : 0 < m) (hu : MDifferentiable I₁ Iℂ u)
    {a : ℂ} (he : ∀ y, u y ^ m = f y - a) : u ∈ O 1 q d := by
  obtain ⟨M,hM,h⟩ := (show HasGrowth q d f from hf.2)
  refine mem_growthSpace.mpr ⟨hu,M + ‖a‖ + 1,by positivity,fun y => ?_⟩
  have h₁ : 1 ≤ (1 + dist q y)^d := one_le_pow₀ (by simp)
  rcases le_total ‖u y‖ 1 with hl|hl
  · exact hl.trans (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg a]) h₁)
  refine (le_self_pow₀ hl hm.ne').trans ?_
  rw [← norm_pow,he,add_mul,one_mul,add_mul]
  have h₂ := le_mul_of_one_le_right (norm_nonneg a) h₁
  linarith only [h₂,h₁,norm_sub_le (f y) a,h y]

private theorem curve_uniformization_by_valence
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ y z, f y ≠ f z)
    (hu : ∀ y, f y = f x → y = x)
    (k : ℕ) (hk : ∀ a, {y | f y = a}.ncard ≤ k) :
    BiholomorphicToSpace 1 X := by
  induction k generalizing f with
  | zero =>
    have hfin := (K.curve_fiber_bound ha hc hd hb hf hne (f x)).1
    exact (not_lt_of_ge (hk (f x)) ((Set.ncard_pos hfin).mpr ⟨x,rfl⟩)).elim
  | succ k ih =>
    have hh : MDifferentiable I₁ Iℂ f := hf.1
    have ho := K.curve_open ha hc hd hb hf hne
    by_cases hreg : mfderiv I₁ Iℂ f x ≠ 0
    · exact Curve.biholomorphic_of_simple_fiber hh (K.curve_proper ha hc hd hb hf hne)
        (K.curve_surjective ha hc hd hb hf hne) ho hreg hu
    obtain ⟨m,r,hm,hop,hr⟩ := Curve.critical_power hh ho (not_ne_iff.mp hreg)
    have hm' : 0 < m := by omega
    obtain ⟨G,hG,hpow⟩ := Curve.global_root (f:=fun y => f y - f x) hm'
      (hh.sub mdifferentiable_const) (fun z he => hu z (sub_eq_zero.mp he)) hr
    have hG' := root_same_growth hf hm' hG hpow
    have hne' : ∃ y z, G y ≠ G z := by
      obtain ⟨y,z,hyz⟩ := hne
      exact ⟨y,z,fun he => hyz (sub_left_inj.mp ((hpow y).symm.trans (by rw [he,hpow])))⟩
    have hu' (y : X) (he : G y = G x) : y = x := by
      exact hu y (sub_left_inj.mp ((hpow y).symm.trans (by rw [he,hpow])))
    apply ih hG' hne' hu'
    intro a
    by_cases ha₀ : a = 0
    · subst a
      have hsub : {z | G z = 0} ⊆ {x} := by
        intro z hz
        exact hu z (sub_eq_zero.mp ((hpow z).symm.trans (by
          rw [show G z = 0 from hz,zero_pow hm'.ne'])))
      obtain ⟨t,Y,-,hY,hc'⟩ := (Curve.nearby_sheets hm' hop
        (hr.mono fun _ h => h.1) univ_mem).exists
      have hcard := (Set.ncard_le_ncard hY
        (K.curve_fiber_bound ha hc hd hb hf hne _).1).trans (hk _)
      have hs := Set.ncard_le_ncard hsub (Set.finite_singleton _)
      rw [Set.ncard_singleton] at hs
      omega
    let v₀ : Curve.Root m := ⟨1,(Polynomial.mem_nthRootsFinset hm' _).mpr (one_pow _)⟩
    let _ : Nontrivial (Curve.Root m) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Curve.card_root hm'];omega)
    obtain ⟨v,hv⟩ := exists_ne v₀
    obtain ⟨w,hw⟩ := K.curve_surjective ha hc hd hb hG' hne' (v.val * a)
    have hsub : {y | G y = a} ⊂ {y | f y = f x + a^m} := by
      constructor
      · intro y hy
        exact sub_eq_iff_eq_add'.mp ((hpow y).symm.trans (by rw [show G y = a from hy]))
      · intro h
        have he : G w = a := h (sub_eq_iff_eq_add'.mp ((hpow w).symm.trans (by
          rw [hw,mul_pow,Curve.root_pow hm',one_mul])))
        exact hv (Subtype.ext (mul_right_cancel₀ ha₀ (hw.symm.trans (he.trans (one_mul a).symm))))
    exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard hsub
      (K.curve_fiber_bound ha hc hd hb hf hne _).1).trans_le (hk _))

/-- Any singleton fiber suffices on a simply connected curve, with no
restriction on the growth order or on the multiplicity of that fiber.
Successive roots reduce the valence until the fiber is simple. -/
theorem curve_uniformization_of_singleton
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ y z, f y ≠ f z)
    (hu : ∀ y, f y = f x → y = x) : BiholomorphicToSpace 1 X :=
  K.curve_uniformization_by_valence ha hc hd hb hf hne hu d
    (fun a => (K.curve_fiber_bound ha hc hd hb hf hne a).2)

end KahlerRigidity.Liu.ParallelComplexStructure
