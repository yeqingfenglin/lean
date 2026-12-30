import KahlerRigidity.NullSpan
import KahlerRigidity.LinearIsometry

/-!
# Descent from a radial parametrization

If a radial surjection is distance decreasing from the origin and every
point admits a lift of the same distance, then equality of dimensions
at one order forces equality at all lower orders. In complex dimension
one the first threshold coincides with the maximal dimension. This lets
the linear coordinate on the exponential domain descend without any
assumption on the topology of the manifold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MvPolynomial
open scoped Manifold ContDiff

namespace KahlerRigidity

open CheegerColding

/-- Descent of all lower growth orders through a radial parametrization. -/
theorem radial_descent {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {A : Subalgebra ℂ (Y → ℂ)} {B : Subalgebra ℂ (X → ℂ)}
    {p : Y} {q : X} (π : X → Y) (h₀ : π q = p)
    (hπ : ∀ x, dist p (π x) ≤ dist q x)
    (hl : ∀ y, ∃ x, π x = y ∧ dist q x = dist p y)
    (hh : ∀ f ∈ A, f ∘ π ∈ B) {j d : ℕ} (hj : j ≤ d)
    (hp : 0 < Module.finrank ℂ (growthSpace B q d))
    (he : Module.finrank ℂ (growthSpace B q d) ≤ Module.finrank ℂ (growthSpace A p d)) :
    Function.Bijective (pullbackMap A B π p q j h₀ (by rwa [h₀]) hh) := by
  have hl' : Function.Surjective π := fun y => (hl y).imp fun _ h => h.1
  have hle : ∀ x, dist (π q) (π x) ≤ dist q x := by rwa [h₀]
  let : Module.Finite ℂ (growthSpace B q d) := Module.finite_of_finrank_pos hp
  let : Module.Finite ℂ (growthSpace A p d) := Module.finite_of_finrank_pos (hp.trans_le he)
  have hi := pullback_injective A B π p q d h₀ hle hh hl'
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((LinearMap.finrank_le_finrank_of_injective hi).antisymm he)).mp hi
  refine ⟨pullback_injective A B π p q j h₀ hle hh hl',fun u => ?_⟩
  obtain ⟨a,ha⟩ := hs ⟨u.val,growth_mono hj u.property⟩
  have hu : ∀ x, a.val (π x) = u.val x := congrFun (congrArg Subtype.val ha)
  obtain ⟨M,hM,hb⟩ := (mem_growthSpace.mp u.property).2
  refine ⟨⟨a.val,mem_growthSpace.mpr ⟨a.property.1,M,hM,?_⟩⟩,Subtype.ext (funext hu)⟩
  intro y
  obtain ⟨x,hx,heq⟩ := hl y
  rw [← heq,← hx,hu]
  exact hb x

/-- Comparison dimension for the exponential domain of a complex curve. -/
theorem plane_dimension (d : ℕ) :
    Module.finrank ℂ (growthSpace (holAlgebra 𝓘(ℂ,ℂ) ℂ) 0 d) = N₁ 1 d := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let A := holAlgebra 𝓘(ℂ,ℂ) ℂ
  have ha (f) : f ∈ A ↔ Differentiable ℂ (f ∘ e.toEquiv) := by
    change MDifferentiable _ _ f ↔ _
    rw [mdifferentiable_iff_differentiable]
    constructor
    · exact fun hf => hf.comp e.differentiable
    · intro hf
      change Differentiable ℂ (f ∘ e) at hf
      simpa only [Function.comp_assoc, ContinuousLinearEquiv.self_comp_symm,
        Function.comp_id] using! hf.comp e.symm.differentiable
  have h := (polynomialEquiv A e.toEquiv e.lipschitz e.symm.lipschitz ha d).finrank_eq
  rw [finrank_degree_le, Fintype.card_fin] at h
  rw [show e.toEquiv 0 = 0 from map_zero e] at h
  exact h.symm

theorem curve_threshold {d : ℕ} (hpos : 1 ≤ d) : N₂ 1 d + 1 = N₁ 1 d := by
  have hp : 0 < N₁ 1 d := Nat.choose_pos (Nat.le_add_left _ _)
  unfold N₂
  rw [show 1 + d - 2 = d - 1 by omega,Nat.choose_self,Nat.sub_add_cancel hp]

theorem linear_dimension_of_radial_curve {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin 1 → ℂ) X] {p : X} {d : ℕ} {F : ℂ → X}
    (h₀ : F 0 = p) (hF : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ, Fin 1 → ℂ) F)
    (hu : ∀ z, dist p (F z) ≤ ‖z‖)
    (hl : ∀ y, ∃ z, F z = y ∧ ‖z‖ = dist p y)
    (hpos : 1 ≤ d) (hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d)) :
    Module.finrank ℂ (O 1 p 1) = 2 := by
  rw [curve_threshold hpos] at hsize
  have hh (f) (hf : f ∈ holomorphicAlgebra 1 (X := X)) :
      f ∘ F ∈ holAlgebra 𝓘(ℂ,ℂ) ℂ :=
    (show MDifferentiable 𝓘(ℂ,Fin 1 → ℂ) 𝓘(ℂ,ℂ) f from hf).comp hF
  have h := radial_descent F h₀ (by simpa using hu) (by simpa using hl) hh hpos
    (by rw [plane_dimension]; exact Nat.choose_pos (Nat.le_add_left _ _))
    (by rw [plane_dimension]; exact hsize)
  exact (LinearEquiv.ofBijective _ h).finrank_eq.trans ((plane_dimension 1).trans (by decide))

end KahlerRigidity
