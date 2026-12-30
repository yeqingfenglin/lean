import KahlerRigidity.CurveUniformizationRoots

/-!
# Critical points and valence on a curve

Factor a nonconstant map near a critical point as a power of an open
holomorphic coordinate. Perturbing the critical value gives at least as
many distinct nearby sheets as the local degree. If the local degree
reaches the global valence bound, this excludes any other preimage.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Filter Set
open scoped Manifold Topology Bundle

namespace KahlerRigidity.Liu.Curve

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] [IsManifold I₁ 1 X]
    {x : X} {f : X → ℂ}

omit [IsManifold I₁ 1 X] in
theorem regular_of_derivative_ne_zero
    (h : mfderiv I₁ Iℂ f x ≠ 0) : (mfderiv I₁ Iℂ f x).IsInvertible := by
  let L : E₁ →ₗ[ℂ] ℂ := (mfderiv I₁ Iℂ f x).toLinearMap
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hz
    exact h (ContinuousLinearMap.ext hz)
  have hsurj : Function.Surjective L := by
    intro w
    exact ⟨(w / L v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  have hdim : Module.finrank ℂ E₁ = Module.finrank ℂ ℂ := by simp
  exact ⟨(LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj,
      hsurj⟩).toContinuousLinearEquiv,rfl⟩

private theorem power_germ {F : ℂ → ℂ} {a : ℂ}
    (hF : AnalyticAt ℂ F a) (hz : F a = 0) (hcrit : deriv F a = 0)
    (hne : ¬∀ᶠ z in 𝓝 a, F z = 0) :
    ∃ (m : ℕ) (R : ℂ → ℂ), 2 ≤ m ∧ map R (𝓝 a) = 𝓝 0 ∧
      ∀ᶠ z in 𝓝 a, R z ^ m = F z ∧ DifferentiableAt ℂ R z := by
  obtain ⟨m,G,hg,hga,he⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hm : 0 < m := by
    by_contra! h
    exact hga (by simpa [hz,Nat.eq_zero_of_le_zero h] using he.self_of_nhds.symm)
  let H := unitRoot m (G a) ∘ G
  let R (z : ℂ) := (z-a) * H z
  have hH : AnalyticAt ℂ H a := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp hg,
      hg.continuousAt.eventually (unitRoot_diff hga m)] with z hz hz'
    exact hz'.comp z hz
  have hR : AnalyticAt ℂ R a := (analyticAt_id.sub analyticAt_const).mul hH
  have hRa : R a = 0 := by simp [R]
  have hH' (w : ℂ) : H w ^ m = G w := unitRoot_pow hm hga _
  have hR' : deriv R a ≠ 0 := by
    have hder : HasDerivAt R (H a) a := by
      simpa only [sub_self,zero_mul,one_mul,add_zero] using!
        ((hasDerivAt_id' a).sub_const a).mul hH.differentiableAt.hasDerivAt
    rw [hder.deriv]
    exact fun h => hga ((hH' a).symm.trans (by rw [h,zero_pow hm.ne']))
  have he' : ∀ᶠ z in 𝓝 a, R z ^ m = F z := by
    filter_upwards [he] with z hz'
    unfold R
    rw [mul_pow,hH',hz',smul_eq_mul]
  have hm' : 2 ≤ m := by
    by_contra! h
    have he'' : R =ᶠ[𝓝 a] F := by simpa only [show m = 1 by omega,pow_one] using! he'
    exact hR' (he''.deriv_eq.trans hcrit)
  exact ⟨m,R,hm',by rw [hR.hasStrictDerivAt.map_nhds_eq hR',hRa],
    he'.and (Complex.analyticAt_iff_eventually_differentiableAt.mp hR)⟩

/-- A critical point of a nonconstant holomorphic function on a complex
curve has a local power representation, in an open coordinate. -/
theorem critical_power (hf : MDifferentiable I₁ Iℂ f) (ho : IsOpenMap f)
    (hcrit : mfderiv I₁ Iℂ f x = 0) :
    ∃ (m : ℕ) (r : X → ℂ), 2 ≤ m ∧ map r (𝓝 x) = 𝓝 0 ∧
      ∀ᶠ z in 𝓝 x, r z ^ m = f z - f x ∧ MDifferentiableAt I₁ Iℂ r z := by
  let e := chartAt E₁ x
  let L := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let a := L (e x)
  let S := e.symm ∘ L.symm
  let T := L ∘ e
  let F (z : ℂ) := (f ∘ S) z - f x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : L.symm a ∈ e.target := by simp only [a,L.symm_apply_apply]; exact e.map_source hx
  have hS : S a = x := by simp only [S,a,Function.comp_apply,L.symm_apply_apply,e.left_inv hx]
  have hT : map T (𝓝 x) = 𝓝 a := by
    unfold T
    rw [← Filter.map_map,e.map_nhds_eq hx]
    exact L.toHomeomorph.map_nhds_eq _
  have hs : ∀ᶠ z in 𝓝 a, MDifferentiableAt Iℂ I₁ S z := by
    filter_upwards [L.symm.continuous.continuousAt.eventually (e.open_target.mem_nhds hy)]
      with z hz
    exact (mdifferentiableAt_atlas_symm (I:=I₁) (e:=e) (chart_mem_atlas _ _) hz).comp z
      (L.symm.differentiable.mdifferentiable z)
  have hF : AnalyticAt ℂ F a := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hs] with z hz
    exact ((hf _).comp z hz).differentiableAt.sub_const _
  have hFa : F a = 0 := by simp [F,hS]
  have hcrit' : deriv F a = 0 := by
    have hF' : fderiv ℂ (f ∘ S) a = 0 := by
      rw [← mfderiv_eq_fderiv,mfderiv_comp _ (hf _) hs.self_of_nhds, hS,hcrit]
      simp
    have hd : deriv (f ∘ S) a = 0 := by rw [← fderiv_apply_one_eq_deriv,hF'];rfl
    exact (((hf _).comp a hs.self_of_nhds).differentiableAt.hasDerivAt.sub_const _).deriv.trans hd
  have he (y : X) (hy : y ∈ e.source) : F (T y) = f y - f x := by
    simp [F,T,S,e.left_inv hy]
  have hne : ¬∀ᶠ z in 𝓝 a, F z = 0 := by
    intro h
    have hm : ∀ᶠ y in 𝓝 x, f y = f x := by
      filter_upwards [e.open_source.mem_nhds hx,(show Tendsto T (𝓝 x) (𝓝 a) from hT.le).eventually h]
        with y hy he'
      exact sub_eq_zero.mp ((he y hy).symm.trans he')
    have hs : {f x} ∈ 𝓝 (f x) :=
      mem_of_superset (ho.image_mem_nhds hm) (by rintro _ ⟨y,hy,rfl⟩;exact hy)
    obtain ⟨z,hz,hz'⟩ := (eventually_mem_nhdsWithin (a:=f x) (s:={f x}ᶜ) |>.and
      (eventually_nhdsWithin_of_eventually_nhds hs)).exists
    exact hz hz'
  obtain ⟨m,R,hm,hmap,hr⟩ := power_germ hF hFa hcrit' hne
  refine ⟨m,R ∘ T,hm,by rw [← Filter.map_map,hT,hmap],?_⟩
  filter_upwards [e.open_source.mem_nhds hx,
    (show Tendsto T (𝓝 x) (𝓝 a) from hT.le).eventually hr] with y hy hr'
  exact ⟨hr'.1.trans (he y hy),hr'.2.comp_mdifferentiableAt
    ((L.differentiable.mdifferentiable _).comp y
      (mdifferentiableAt_atlas (I:=I₁) (e:=e) (chart_mem_atlas _ _) hy))⟩

omit [ChartedSpace E₁ X] [IsManifold I₁ 1 X] in
/-- Every neighborhood of a point of local degree m contains m distinct
preimages of each sufficiently small nonzero perturbation by an mth power. -/
theorem nearby_sheets {m : ℕ} {r : X → ℂ} (hm : 0 < m) (hr : map r (𝓝 x) = 𝓝 0)
    (he : ∀ᶠ z in 𝓝 x, r z ^ m = f z - f x)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ Y : Set X, Y ⊆ U ∧ Y ⊆ {z | f z = f x + t^m} ∧ Y.ncard = m := by
  let V := {z | z ∈ U ∧ r z ^ m = f z - f x}
  have hv : r '' V ∈ 𝓝 (0:ℂ) := by
    rw [← hr]
    exact image_mem_map (inter_mem hU he)
  have hmem : ∀ᶠ t in 𝓝 (0:ℂ), ∀ v : Root m, v.val * t ∈ r '' V := by
    refine eventually_all.mpr fun v => (continuousAt_const.mul continuousAt_id).eventually ?_
    simpa using! hv
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hmem] with t ht ht'
  change t ≠ 0 at ht
  choose p hp hp' using ht'
  have hi : Function.Injective p := by
    intro u v huv
    apply Subtype.ext
    exact mul_right_cancel₀ ht ((hp' u).symm.trans (by rw [huv,hp']))
  refine ⟨range p, by rintro _ ⟨v,rfl⟩; exact (hp v).1, ?_,
    by rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,card_root hm]⟩
  rintro _ ⟨v,rfl⟩
  have h := (hp v).2
  rw [hp',mul_pow,root_pow hm,one_mul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

omit [ChartedSpace E₁ X] [IsManifold I₁ 1 X] in
/-- Total ramification uses the full valence. Openness near any additional
preimage would produce one more sheet. -/
theorem unique_fiber_of_maximal_branch {m d : ℕ} {r : X → ℂ} (hm : 0 < m)
    (hr : map r (𝓝 x) = 𝓝 0) (he : ∀ᶠ z in 𝓝 x, r z ^ m = f z - f x)
    (ho : IsOpenMap f)
    (hcard : ∀ a, {y | f y = a}.Finite ∧ {y | f y = a}.ncard ≤ d)
    (hd : d ≤ m) :
    m = d ∧ ∀ z, f z = f x → z = x := by
  constructor
  · obtain ⟨t,Y,-,hs,hc⟩ := (nearby_sheets hm hr he univ_mem).exists
    exact le_antisymm (hc ▸ (Set.ncard_le_ncard hs (hcard _).1).trans (hcard _).2 : m ≤ d) hd
  intro z hz
  by_contra hn
  obtain ⟨U,V,hU,hV,hdis⟩ := t2_separation_nhds (Ne.symm hn)
  have hf : ∀ᶠ t in 𝓝 (0:ℂ), f x + t^m ∈ f '' V := by
    refine (continuousAt_const.add (continuousAt_id.pow m)).eventually ?_
    simpa [zero_pow hm.ne',hz] using! ho.image_mem_nhds hV
  obtain ⟨t,⟨Y,hY,hsub,hc⟩,w,hw,hfw⟩ := ((nearby_sheets hm hr he hU).and
    (eventually_nhdsWithin_of_eventually_nhds hf)).exists
  have heq := Set.eq_of_subset_of_ncard_le hsub
    ((hcard _).2.trans (hd.trans hc.ge)) (hcard _).1
  exact Set.disjoint_left.mp hdis (hY (heq.symm ▸ hfw)) hw

end KahlerRigidity.Liu.Curve
