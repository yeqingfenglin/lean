import KahlerRigidity.CheegerColding.HolomorphicImageCritical
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Selecting ambient coordinates at an immersion point

The rows of an injective differential span the dual tangent space.
Choosing a basis among these rows keeps the original coordinates, so
their growth and any diagonal transformation laws are preserved.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Module KahlerRigidity.CheegerColding
open scoped Manifold

namespace LiuUniformization

variable {n N : ℕ}

/-- An injective rectangular map has a nonsingular square coordinate minor. -/
theorem exists_invertible_minor (A : (Fin n → ℂ) →L[ℂ] (Fin N → ℂ))
    (hi : Function.Injective A) :
    ∃ σ : Fin n ↪ Fin N, Function.Injective (fun z i => A z (σ i)) := by
  classical
  let row : Fin N → Dual ℂ (Fin n → ℂ) :=
    fun j => (LinearMap.proj j).comp A.toLinearMap
  have htop : Submodule.span ℂ (Set.range row) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! hall
    apply hz
    apply hi
    rw [map_zero]
    exact funext fun j => hall (row j) ⟨j, rfl⟩
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℂ row
  let _ : Fintype κ := Fintype.ofInjective a ha
  have hfull := hspan.trans htop
  let b := Basis.mk hlin hfull.ge
  have hcard : Fintype.card κ = n := by
    rw [← finrank_eq_card_basis b, Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  intro u v huv
  have heq (f : Dual ℂ (Fin n → ℂ)) : f u = f v := by
    have hf : f ∈ Submodule.span ℂ (Set.range (row ∘ a)) := by rw [hfull]; trivial
    refine Submodule.span_induction (p := fun g _ => g u = g v) ?_ rfl ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective k
      exact congrFun huv i
    · intro f g _ _ hf hg
      exact congrArg₂ (· + ·) hf hg
    · intro c f _ hf
      exact congrArg (c • ·) hf
  exact hi (funext fun j => heq (row j))

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  {F : X → Fin N → ℂ} {x : X}

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iᴺ" => 𝓘(ℂ, Fin N → ℂ)

/-- At an immersion point, some distinct components give local coordinates. -/
theorem exists_regular_subfamily (hf : MDifferentiable Iₙ Iᴺ F)
    (hinj : Function.Injective (mfderiv Iₙ Iᴺ F x)) :
    ∃ σ : Fin n ↪ Fin N, x ∈ HolomorphicImage.regular (fun y i => F y (σ i)) := by
  obtain ⟨σ, hσ⟩ := exists_invertible_minor (mfderiv Iₙ Iᴺ F x) hinj
  let P : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
  refine ⟨σ, ?_⟩
  change (mfderiv Iₙ Iₙ (P ∘ F) x).IsInvertible
  rw [mfderiv_comp _ (P.differentiable.mdifferentiable _) (hf x),
    mfderiv_eq_fderiv, P.hasFDerivAt.fderiv]
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (P.comp (mfderiv Iₙ Iᴺ F x)).toLinearMap
  have hL : Function.Injective L := hσ
  exact ⟨(LinearEquiv.ofBijective L
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv, rfl⟩

/-- A coordinate projection regular at the specified immersion point. -/
theorem exists_regular_projection (hf : MDifferentiable Iₙ Iᴺ F)
    (hinj : Function.Injective (mfderiv Iₙ Iᴺ F x)) :
    ∃ σ : Fin n → Fin N, x ∈ HolomorphicImage.regular (fun y i => F y (σ i)) := by
  obtain ⟨σ, hσ⟩ := exists_regular_subfamily hf hinj
  exact ⟨σ, hσ⟩

end LiuUniformization
