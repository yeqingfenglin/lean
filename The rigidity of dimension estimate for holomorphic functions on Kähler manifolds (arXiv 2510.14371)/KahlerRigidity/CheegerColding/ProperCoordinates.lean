import KahlerRigidity.CheegerColding.HolomorphicImageCritical
import KahlerRigidity.Manifold
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper holomorphic coordinates

An everywhere regular holomorphic map to complex affine space has local
holomorphic inverses. Properness makes its discrete fibers finite, hence
it gives a covering. Lifting the identity of the simply connected target
then produces a two-sided inverse when the source is connected.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KahlerRigidity.CheegerColding

open Filter Set
open scoped Manifold Topology

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {F : X → Fin n → ℂ}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)

/-- A regular point has an inverse branch holomorphic at its image. -/
theorem inverse_branch_of_regular (hf : MDifferentiable Iₙ Iₙ F)
    {x : X} (hx : x ∈ HolomorphicImage.regular F) :
    ∃ U : OpenPartialHomeomorph X E, x ∈ U.source ∧ EqOn F U U.source ∧
      MDifferentiableAt Iₙ Iₙ U.symm (F x) := by
  let e := chartAt E x
  let G := F ∘ e.symm
  have he : x ∈ e.source := mem_chart_source _ _
  have hm := mdifferentiableAt_atlas_symm (I := Iₙ) (e := e)
    (chart_mem_atlas _ _) (e.map_source he)
  have hi : (mfderiv Iₙ Iₙ e.symm (e x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := Iₙ) (x := x)
      ((extChartAt Iₙ x).map_source (show x ∈ (extChartAt Iₙ x).source by
        simpa only [extChartAt_source] using he))
    rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
    exact h
  have hreg : (fderiv ℂ G (e x)).IsInvertible := by
    have hF : (mfderiv Iₙ Iₙ F (e.symm (e x))).IsInvertible := by
      rw [e.left_inv he]
      exact hx
    rw [← mfderiv_eq_fderiv,mfderiv_comp _ (hf _) hm]
    exact hF.comp hi
  obtain ⟨L,hL⟩ := hreg
  have ha : AnalyticAt ℂ G (e x) := HolomorphicImage.analytic_in_chart hf x _ (e.map_source he)
  have hd : HasStrictFDerivAt G (L : E →L[ℂ] E) (e x) := by
    rw [hL]
    exact ha.hasStrictFDerivAt
  let T := hd.toOpenPartialHomeomorph G
  have ht : e x ∈ T.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e.trans T,⟨he,ht⟩,?_,?_⟩
  · intro y hy
    change F y = F (e.symm (e y))
    rw [e.left_inv hy.1]
  · have hfx : F x = T (e x) := (congrArg F (e.left_inv he)).symm
    have ht' : MDifferentiableAt Iₙ Iₙ T.symm (T (e x)) :=
      mdifferentiableAt_iff_differentiableAt.mpr hd.to_localInverse.hasFDerivAt.differentiableAt
    rw [hfx]
    change MDifferentiableAt Iₙ Iₙ (e.symm ∘ T.symm) (T (e x))
    refine MDifferentiableAt.comp _ ?_ ht'
    rw [T.left_inv ht]
    exact hm

/-- The inverse of a bijective regular holomorphic map is holomorphic. -/
theorem holomorphic_inverse_of_bijective_regular (hf : MDifferentiable Iₙ Iₙ F)
    (hbij : Function.Bijective F) (hr : ∀ x, x ∈ HolomorphicImage.regular F) :
    MDifferentiable Iₙ Iₙ (Equiv.ofBijective F hbij).symm := by
  intro y
  obtain ⟨x,rfl⟩ := hbij.2 y
  obtain ⟨U,hx,hU,hD⟩ := inverse_branch_of_regular hf (hr x)
  have hy : F x ∈ U.target := (hU hx).symm ▸ U.map_source hx
  apply hD.congr_of_eventuallyEq
  filter_upwards [U.open_target.mem_nhds hy] with z hz
  apply hbij.1
  exact ((Equiv.ofBijective F hbij).apply_symm_apply z).trans
    ((hU (U.map_target hz)).trans (U.right_inv hz)).symm

/-- Bijective regular coordinates give a biholomorphic parametrization. -/
theorem biholomorphic_of_bijective_regular (hf : MDifferentiable Iₙ Iₙ F)
    (hbij : Function.Bijective F) (hr : ∀ x, x ∈ HolomorphicImage.regular F) :
    BiholomorphicToSpace n X :=
  ⟨Equiv.ofBijective F hbij,hf,holomorphic_inverse_of_bijective_regular hf hbij hr⟩

/-- Properness makes the fibers of the local homeomorphism finite. -/
theorem covering_of_proper_regular (hf : MDifferentiable Iₙ Iₙ F)
    (hp : IsProperMap F) (hr : ∀ x, x ∈ HolomorphicImage.regular F) :
    IsCoveringMap F := by
  have hlocal : IsLocalHomeomorph F := by
    refine IsLocalHomeomorph.mk F fun x => ?_
    obtain ⟨U,hx,hU,_⟩ := inverse_branch_of_regular hf (hr x)
    exact ⟨U,hx,hU⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => ?_) hlocal.isLocalHomeomorphOn
  refine (hp.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph F subset_rfl ?_)
  intro x _
  obtain ⟨e,hx,he⟩ := hlocal x
  exact ⟨e,hx,he.symm⟩

variable [ConnectedSpace X]

/-- A connected covering of the simply connected target has one sheet. -/
theorem bijective_of_proper_regular (hf : MDifferentiable Iₙ Iₙ F)
    (hp : IsProperMap F) (hr : ∀ x, x ∈ HolomorphicImage.regular F) :
    Function.Bijective F := by
  have hcov := covering_of_proper_regular hf hp hr
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨G,⟨hx,hG⟩,_⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id E) (F x) x rfl
  change F ∘ G = id at hG
  have hleft : G ∘ F = id := by
    apply hcov.eq_of_comp_eq (G.continuous.comp hf.continuous) continuous_id _ x hx
    rw [← Function.comp_assoc,hG,Function.id_comp,Function.comp_id]
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse G F from congrFun hleft),
    Function.RightInverse.surjective (show Function.RightInverse G F from congrFun hG)⟩

/-- A proper holomorphic map to affine space with everywhere invertible
complex differential uniformizes the connected source. -/
theorem biholomorphic_of_proper_regular (hf : MDifferentiable Iₙ Iₙ F)
    (hp : IsProperMap F) (hr : ∀ x, x ∈ HolomorphicImage.regular F) :
    BiholomorphicToSpace n X :=
  biholomorphic_of_bijective_regular hf (bijective_of_proper_regular hf hp hr) hr

end KahlerRigidity.CheegerColding
