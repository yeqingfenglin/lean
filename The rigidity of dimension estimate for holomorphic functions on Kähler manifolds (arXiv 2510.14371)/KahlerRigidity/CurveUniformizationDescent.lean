import KahlerRigidity.CurveUniformizationSingleton
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Descent of conformal uniformization along proper covers

Inverting a proper entire self-map at infinity yields a removable
singularity. Liouville's theorem then shows that a map without fixed
points is a translation. Its orbit contradicts compactness of the
fiber of a proper deck projection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT Metric Bornology
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.Liu.Curve

private theorem ratio_limit {τ : ℂ → ℂ} (hd : Differentiable ℂ τ)
    (ht : Tendsto τ (cobounded ℂ) (cobounded ℂ)) :
    ∃ a : ℂ, Tendsto (fun z => z / τ z) (cobounded ℂ) (𝓝 a) := by
  let H (w : ℂ) := if w = 0 then 0 else (τ w⁻¹)⁻¹
  have he : H =ᶠ[𝓝[≠] 0] (fun w => (τ w⁻¹)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact if_neg hw
  have hc : ContinuousAt H 0 := by
    rw [continuousAt_iff_punctured_nhds, show H 0 = 0 from if_pos rfl]
    exact (tendsto_inv₀_cobounded.comp (ht.comp tendsto_inv₀_nhdsNE_zero)).congr' he.symm
  have hd' : ∀ᶠ w in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H w := by
    filter_upwards [self_mem_nhdsWithin,
      (ht.comp tendsto_inv₀_nhdsNE_zero).eventually_ne_cobounded 0] with w hw hw'
    have hw₀ : w ≠ 0 := hw
    apply (((hd _).comp w (differentiableAt_id.inv hw₀)).inv hw').congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hw₀] with z hz
    exact if_neg hz
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd' hc
  refine ⟨deriv H 0,?_⟩
  have h := (hasDerivAt_iff_tendsto_slope.mp ha.differentiableAt.hasDerivAt).comp
    tendsto_inv₀_cobounded'
  refine h.congr' ?_
  filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
  simp [slope_def_field,H,hz,div_eq_mul_inv,mul_comm]

/-- A proper entire map without a fixed point is a translation. The
inverted map extends across infinity and controls the quotient z/τ(z). -/
theorem translation_of_no_fixed_point {τ : ℂ → ℂ} (hd : Differentiable ℂ τ)
    (hp : IsProperMap τ) (hne : ∀ z, τ z ≠ z) : ∀ z, τ z = z + τ 0 := by
  have ht := (isProperMap_iff_tendsto_cocompact.mp hp).2
  rw [← Metric.cobounded_eq_cocompact] at ht
  obtain ⟨a,ha⟩ := ratio_limit hd ht
  have ha' : a = 1 := by
    by_contra h
    have hl : Tendsto (fun z : ℂ => (τ z - z)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have h' := (tendsto_inv₀_cobounded.comp ht).div
        ((tendsto_const_nhds (x:=(1:ℂ))).sub ha) (sub_ne_zero.mpr (Ne.symm h))
      rw [zero_div] at h'
      refine h'.congr' ?_
      filter_upwards [ht.eventually_ne_cobounded 0] with z hz
      change (τ z)⁻¹ / (1 - z / τ z) = _
      rw [← div_self hz,← sub_div,div_div_eq_mul_div,inv_mul_cancel₀ hz,one_div]
    have hdiff : Differentiable ℂ (fun z => (τ z - z)⁻¹) :=
      (hd.sub differentiable_id).inv (fun z => sub_ne_zero.mpr (hne z))
    exact inv_ne_zero (sub_ne_zero.mpr (hne 0)) (hdiff.apply_eq_of_tendsto_cocompact 0 hl)
  subst a
  have hl : Tendsto (dslope τ 0) (cocompact ℂ) (𝓝 1) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h := (ha.inv₀ one_ne_zero).sub (tendsto_inv₀_cobounded.const_mul (τ 0))
    rw [inv_one,mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
    rw [dslope_of_ne _ hz,slope_def_field,sub_zero,sub_div,inv_div,div_eq_mul_inv (τ 0)]
  have hdiff : Differentiable ℂ (dslope τ 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
  intro z
  by_cases hz : z = 0
  · simp [hz]
  have he := hdiff.apply_eq_of_tendsto_cocompact z hl
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,div_eq_iff hz,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

/-- No nontrivial deck transformation of a proper holomorphic covering
of a surface by the plane can act freely. -/
theorem injective_of_plane_cover {X : Type*} [MetricSpace X] {p : ℂ → X}
    (hc : IsCoveringMap p) (hp : IsProperMap p)
    (hhol : ∀ τ : ℂ → ℂ, Continuous τ → p ∘ τ = p → Differentiable ℂ τ) :
    Function.Injective p := by
  intro x y he
  obtain ⟨τ,⟨hx,hτ⟩,-⟩ := hc.existsUnique_continuousMap_lifts ⟨p,hc.continuous⟩ x y he.symm
  change p ∘ τ = p at hτ
  by_contra hn
  have hne (z : ℂ) : τ z ≠ z := by
    intro hz
    have h : ⇑τ = id := hc.eq_of_comp_eq τ.continuous continuous_id hτ z hz
    exact hn ((congrFun h x).symm.trans hx)
  have hproper : IsProperMap τ := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨τ.continuous,fun s hs => ?_⟩
    apply (hp.isCompact_preimage (hs.image hc.continuous)).of_isClosed_subset
      (hs.isClosed.preimage τ.continuous)
    intro z hz
    exact ⟨τ z,hz,congrFun hτ z⟩
  have htrans := translation_of_no_fixed_point (hhol _ τ.continuous hτ) hproper hne
  have hiter (n : ℕ) : p ((n:ℂ) * τ 0) = p 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← htrans]
      exact (congrFun hτ _).trans ih
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp
    (hp.isCompact_preimage (isCompact_singleton (x:=p 0))).isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt (M / ‖τ 0‖)
  have h := hM ((n:ℂ) * τ 0) (hiter n)
  rw [norm_mul,Complex.norm_natCast] at h
  exact h.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr (hne 0))).mp hn)

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

/-- Descent only needs the biholomorphic type of the covering surface.
There is no assumption about an isometry to the Euclidean metric. -/
theorem biholomorphic_of_proper_cover {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace E₁ X] [ChartedSpace E₁ Y] {π : Y → X} (hc : IsCoveringMap π)
    (hπ : Function.Surjective π) (hd : IsLocalDiffeomorph I₁ I₁ 1 π)
    (hp : IsProperMap π) (hb : BiholomorphicToSpace 1 Y) :
    SimplyConnectedSpace X ∧ BiholomorphicToSpace 1 X := by
  obtain ⟨e,he,he'⟩ := hb
  let L := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let u : Y ≃ₜ ℂ := (Homeomorph.mk e he.continuous he'.continuous).trans L.toHomeomorph
  let p : ℂ → X := π ∘ u.symm
  have hu : MDifferentiable I₁ Iℂ u := L.differentiable.mdifferentiable.comp he
  have hu' : MDifferentiable Iℂ I₁ u.symm := he'.comp L.symm.differentiable.mdifferentiable
  have hs := sheets_of_localDiffeomorph hd
  have hh := hd.mdifferentiable one_ne_zero
  have hin : Function.Injective p := by
    refine injective_of_plane_cover (hc.comp_homeomorph u.symm) (hp.comp u.symm.isProperMap) ?_
    intro τ hcont hτ
    let T := u.symm ∘ τ ∘ u
    have hT : MDifferentiable I₁ I₁ T := by
      refine holomorphic_lift hs (u.symm.continuous.comp (hcont.comp u.continuous)) ?_
      have heq : π ∘ T = π := by
        funext z
        exact (congrFun hτ (u z)).trans (congrArg π (u.symm_apply_apply z))
      rwa [heq]
    have heq : u ∘ T ∘ u.symm = τ := by funext z; simp [T]
    rw [← heq]
    exact mdifferentiable_iff_differentiable.mp (hu.comp (hT.comp hu'))
  have hi : Function.Injective π := by
    intro x y hxy
    exact u.injective (hin (by simp [p,hxy] : p (u x) = p (u y)))
  let H := (Equiv.ofBijective π ⟨hi,hπ⟩).toHomeomorphOfContinuousOpen hc.continuous hd.isOpenMap
  let _ : ContractibleSpace X := (H.symm.trans u).contractibleSpace
  have hH : MDifferentiable I₁ I₁ H.symm := by
    apply holomorphic_lift hs H.symm.continuous
    rw [show π ∘ H.symm = id from funext (fun z => H.apply_symm_apply z)]
    exact mdifferentiable_id
  exact ⟨inferInstance, H.symm.toEquiv.trans e,he.comp hH,hh.comp he'⟩

end KahlerRigidity.Liu.Curve

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ}

omit [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X] in
/-- At any finite growth threshold, conformal uniformization on the
universal cover suffices, with no flatness condition on its metric. -/
theorem curve_descent (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hsize : N₃ 1 d + 1 ≤ Module.finrank ℂ (O 1 q d)) (L : KahlerLift 1 K)
    (hL : BiholomorphicToSpace 1 L.V) :
    SimplyConnectedSpace X ∧ BiholomorphicToSpace 1 X := by
  obtain ⟨f,hf,hne⟩ := curve_function_of_threshold hsize
  exact Curve.biholomorphic_of_proper_cover L.cover L.onto L.complex
    (K.curve_lift_bound hc hd hb hf hne L).1 hL

end KahlerRigidity.Liu.ParallelComplexStructure
