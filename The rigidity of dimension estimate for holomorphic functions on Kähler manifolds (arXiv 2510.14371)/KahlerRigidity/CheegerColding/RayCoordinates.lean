import KahlerRigidity.CheegerColding.Amplification

/-!
# From affine behavior on geodesics to global coordinates

If a map into complex coordinate space is affine on every geodesic,
one regular point suffices. The image has interior there. In exponential
parameters about any other point that same image is an affine subspace.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Set
open scoped Topology Manifold ContDiff Bundle
namespace KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X]
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

omit [MetricSpace X] in
private theorem affine_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : X → E} (x : X) (h : F '' univ ∈ 𝓝 (F x))
    {e : V → X} (he : Function.Surjective e) {A : V →ₗ[ℝ] E} {b : E}
    (ha : ∀ v, F (e v) = b + A v) : Function.Surjective A := by
  apply LinearMap.range_eq_top.mp
  have : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
    simp only [isUnit_iff_ne_zero, ← Set.compl_ofPred, Set.ofPred_eq_eq_singleton]
    infer_instance
  apply Submodule.eq_top_of_nonempty_interior'
  refine ⟨F x - b, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ht : Tendsto (fun z => b + z) (𝓝 (F x - b)) (𝓝 (F x)) := by
    simpa using! (continuous_const.add continuous_id : Continuous (fun z => b + z)).tendsto (F x - b)
  filter_upwards [ht.eventually (eventually_mem_set.mpr h)] with z hz
  obtain ⟨y,_,hy⟩ := hz
  obtain ⟨v,rfl⟩ := he y
  exact ⟨v,add_left_cancel ((ha v).symm.trans hy)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  {K : Liu.ParallelComplexStructure D} {F : X → (Fin n → ℂ)}

private theorem regular_of_real (hc : K.AtlasCompatible n)
    (hf : MDifferentiable Iₙ Iₙ F) (x : X)
    (hs : Function.Surjective (mvfderiv (𝓡 m) F x)) : x ∈ HolomorphicImage.regular F := by
  let c := chartAt E x
  let L := F ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hi := mdifferentiableAt_atlas_symm (I := Iₙ) (e := c) (chart_mem_atlas _ _) (c.map_source hx)
  have hl : DifferentiableAt ℂ L (c x) := ((hf _).comp (c x) hi).differentiableAt
  have he : F =ᶠ[𝓝 x] L ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact congrArg F (c.left_inv hy).symm
  have heq : mvfderiv (𝓡 m) F x = mvfderiv (𝓡 m) (L ∘ c) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq (I := 𝓡 m) (I' := 𝓘(ℝ, E)), he.eq_of_nhds]
  have hls : Function.Surjective (fderiv ℂ L (c x)) := by
    intro w
    obtain ⟨v,hv⟩ := hs w
    refine ⟨mvfderiv (𝓡 m) c x v,?_⟩
    rw [heq] at hv
    unfold mvfderiv at hv
    rw [mfderiv_comp (g := L) (f := c) x (hl.restrictScalars ℝ).mdifferentiableAt
      ((hc x).1.mdifferentiableAt (by simp))] at hv
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      hl.fderiv_restrictScalars (𝕜 := ℝ)] at hv
    exact hv
  have hs' : Function.Surjective (mfderiv Iₙ Iₙ F x) := by
    intro w
    obtain ⟨u,hu⟩ := hls w
    unfold L at hu
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hf _) hi, c.left_inv hx] at hu
    exact ⟨_,hu⟩
  let T : E →ₗ[ℂ] E := (mfderiv Iₙ Iₙ F x).toLinearMap
  have hb : Function.Bijective T := ⟨LinearMap.injective_iff_surjective.mpr hs',hs'⟩
  exact ⟨(LinearEquiv.ofBijective T hb).toContinuousLinearEquiv, rfl⟩

/-- A regular growth tuple affine on every geodesic has no branching
and is a bijection. Only surjectivity of exponential parameters is used. -/
theorem bijective_regular_of_rays (hc : K.AtlasCompatible n) (hdim : m = 2*n)
    (hf : MDifferentiable Iₙ Iₙ F) (x : X) (hx : x ∈ HolomorphicImage.regular F)
    (ha : ∀ p : X, ∃ e : TangentSpace (𝓡 m) p → X, Function.Surjective e ∧
      ∀ v, F (e v) = F p + mvfderiv (𝓡 m) F p v) :
    Function.Bijective F ∧ ∀ p, p ∈ HolomorphicImage.regular F := by
  have h := HolomorphicImage.image_mem_nhds hf hx univ_mem
  constructor
  · obtain ⟨e,he,hr⟩ := ha x
    let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := (mvfderiv (𝓡 m) F x).toLinearMap
    have hs := affine_surjective x h (A := A) he hr
    have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Module.finrank ℝ E := by
      rw [finrank_euclideanSpace, Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex,hdim,mul_comm]
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr hs
    constructor
    · intro y z heq
      obtain ⟨u,rfl⟩ := he y
      obtain ⟨v,rfl⟩ := he z
      rw [hr,hr] at heq
      exact congrArg e (hi (add_left_cancel heq))
    · intro y
      obtain ⟨v,hv⟩ := hs (y - F x)
      exact ⟨e v, (hr v).trans ((congrArg (F x + ·) hv).trans (add_sub_cancel _ _))⟩
  · intro p
    obtain ⟨e,he,hr⟩ := ha p
    exact regular_of_real hc hf p (affine_surjective x h
      (A := (mvfderiv (𝓡 m) F p).toLinearMap) he hr)

end KahlerRigidity.CheegerColding
