import LiuUniformization.Projection
import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Pointwise tangency and holomorphic derivations

An ambient holomorphic field which is tangent to an immersion at each
point can be lifted uniquely. Its derivative on every holomorphic
function is holomorphic, as is seen by using a regular coordinate minor.
No regularity of the initially chosen tangent vectors is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter KahlerRigidity KahlerRigidity.CheegerColding
open scoped Manifold Topology

namespace LiuUniformization

variable {n N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "E" => (Fin n → ℂ)
local notation "V" => (Fin N → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)
local notation "Iᴺ" => 𝓘(ℂ, V)
local notation "I₁" => 𝓘(ℂ, ℂ)
local notation "A" => (holomorphicAlgebra n (X := X))

/-- Differentiation in the direction of a field which preserves holomorphicity. -/
def derivationOfField (ξ : ∀ x : X, TangentSpace Iₙ x)
    (hξ : ∀ f : X → ℂ, MDifferentiable Iₙ I₁ f →
      MDifferentiable Iₙ I₁ (fun x => mvfderiv Iₙ f x (ξ x))) :
    Derivation ℂ A A where
  toFun f := ⟨fun x => mvfderiv Iₙ f.val x (ξ x), hξ _ f.property⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    have hf : MDifferentiable Iₙ I₁ f.val := f.property
    have hg : MDifferentiable Iₙ I₁ g.val := g.property
    exact congrArg (fun L => L (ξ x)) (mvfderiv_add (hf x) (hg x))
  map_smul' a f := by
    refine Subtype.ext (funext fun x => ?_)
    have hf : MDifferentiable Iₙ I₁ f.val := f.property
    exact congrArg (fun L => L (ξ x)) (const_smul_mfderiv (hf x) a)
  map_one_eq_zero' := by
    refine Subtype.ext (funext fun x => ?_)
    change mvfderiv Iₙ (fun _ : X => (1 : ℂ)) x (ξ x) = 0
    rw [mvfderiv_const]
    rfl
  leibniz' f g := by
    refine Subtype.ext (funext fun x => ?_)
    have hf : MDifferentiable Iₙ I₁ f.val := f.property
    have hg : MDifferentiable Iₙ I₁ g.val := g.property
    exact congrArg (fun L => L (ξ x)) (mvfderiv_mul (hf x) (hg x))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Near a regular point of a holomorphic map, every scalar holomorphic
function factors analytically through that map. -/
theorem analytic_local_factor {P : X → E} {x : X} (hp : MDifferentiable Iₙ Iₙ P)
    (hr : x ∈ HolomorphicImage.regular P) {f : X → ℂ} (hf : MDifferentiable Iₙ I₁ f) :
    ∃ g : E → ℂ, AnalyticAt ℂ g (P x) ∧ f =ᶠ[𝓝 x] g ∘ P := by
  let e := chartAt E x
  let Q := P ∘ e.symm
  have he : x ∈ e.source := mem_chart_source _ _
  have hm := mdifferentiableAt_atlas_symm (I := Iₙ) (e := e)
    (chart_mem_atlas _ _) (e.map_source he)
  have hi : (mfderiv Iₙ Iₙ e.symm (e x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := Iₙ) (x := x)
      ((extChartAt Iₙ x).map_source (show x ∈ (extChartAt Iₙ x).source by
        simpa only [extChartAt_source] using he))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  have hQ : (fderiv ℂ Q (e x)).IsInvertible := by
    have hP : (mfderiv Iₙ Iₙ P (e.symm (e x))).IsInvertible := by
      rw [e.left_inv he]
      exact hr
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hp _) hm]
    exact hP.comp hi
  obtain ⟨L,hL⟩ := hQ
  have ha : AnalyticAt ℂ Q (e x) := HolomorphicImage.analytic_in_chart hp x _ (e.map_source he)
  have hd : HasStrictFDerivAt Q (L : E →L[ℂ] E) (e x) := by
    rw [hL]
    exact ha.hasStrictFDerivAt
  let U := hd.toOpenPartialHomeomorph Q
  have hu : e x ∈ U.source := hd.mem_toOpenPartialHomeomorph_source
  have hs := U.analyticAt_symm' hu ha hL.symm
  refine ⟨(f ∘ e.symm) ∘ U.symm, ?_, ?_⟩
  · have hpx : P x = U (e x) := (congrArg P (e.left_inv he)).symm
    rw [hpx]
    exact (Liu.analytic_chart x hf).comp_of_eq hs (U.left_inv hu)
  · filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).preimage_mem_nhds
        (U.open_source.mem_nhds hu)] with y hy hy'
    have hpy : P y = U (e y) := (congrArg P (e.left_inv hy)).symm
    simp only [Function.comp_apply, hpy, U.left_inv hy', e.left_inv hy]

/-- Holomorphicity of a pushforward through an immersion suffices to test
the action of a tangent vector field on every holomorphic function. -/
theorem holomorphic_field_action {F Y : X → V} (hF : MDifferentiable Iₙ Iᴺ F)
    (hi : ∀ x, Function.Injective (mfderiv Iₙ Iᴺ F x)) (hY : MDifferentiable Iₙ Iᴺ Y)
    (ξ : ∀ x : X, TangentSpace Iₙ x) (ht : ∀ x, mfderiv Iₙ Iᴺ F x (ξ x) = Y x)
    (f : X → ℂ) (hf : MDifferentiable Iₙ I₁ f) :
    MDifferentiable Iₙ I₁ (fun x => mvfderiv Iₙ f x (ξ x)) := by
  intro x
  obtain ⟨σ,hσ⟩ := exists_regular_projection hF (hi x)
  let L : V →L[ℂ] E := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
  let P := L ∘ F
  have hp : MDifferentiable Iₙ Iₙ P := L.differentiable.mdifferentiable.comp hF
  obtain ⟨g,hg,he⟩ := analytic_local_factor hp hσ hf
  have hD := hg.fderiv.differentiableAt.mdifferentiableAt.comp x (hp x)
  have hL := L.differentiable.mdifferentiable.comp hY
  apply (hD.clm_apply (hL x)).congr_of_eventuallyEq
  filter_upwards [he.eventuallyEq_nhds,
    (hp x).continuousAt.eventually hg.eventually_analyticAt] with y hy hy'
  change mfderiv Iₙ I₁ f y (ξ y) = fderiv ℂ g (P y) (L (Y y))
  rw [hy.mfderiv_eq (I := Iₙ) (I' := I₁)]
  refine (mfderiv_comp_apply y hy'.differentiableAt.mdifferentiableAt (hp y) (ξ y)).trans ?_
  rw [mfderiv_eq_fderiv]
  apply congrArg (fderiv ℂ g (P y))
  refine (mfderiv_comp_apply y (L.differentiable.mdifferentiable _) (hF y) (ξ y)).trans ?_
  rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  exact congrArg L (ht y)

/-- A pointwise tangent holomorphic field on an immersion induces a
derivation of the full algebra of holomorphic functions. -/
theorem exists_derivation_of_tangent {F : Fin N → A} {Y : X → V}
    (hi : ∀ x, Function.Injective (mfderiv Iₙ Iᴺ (fun x i => (F i).val x) x))
    (hY : MDifferentiable Iₙ Iᴺ Y)
    (ht : ∀ x, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ (fun x i => (F i).val x) x v = Y x) :
    ∃ T : Derivation ℂ A A, ∀ i x, (T (F i)).val x = Y x i := by
  let G : X → V := fun x i => (F i).val x
  have hF : MDifferentiable Iₙ Iᴺ G := by
    have hc (i) : MDifferentiable Iₙ I₁ (F i).val := (F i).property
    intro x
    rw [mdifferentiableAt_iff]
    exact ⟨continuousAt_pi.mpr fun i => (hc i x).continuousAt,
      differentiableWithinAt_pi.mpr fun i => (hc i x).differentiableWithinAt_writtenInExtChartAt⟩
  choose ξ hξ using ht
  refine ⟨derivationOfField ξ (holomorphic_field_action hF hi hY ξ hξ), fun i x => ?_⟩
  let L : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change mfderiv Iₙ I₁ (L ∘ G) x (ξ x) = Y x i
  rw [mfderiv_comp_apply _ (L.differentiable.mdifferentiable _) (hF x),
    mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  exact congrArg L (hξ x)

end LiuUniformization
