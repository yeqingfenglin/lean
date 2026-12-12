import KahlerRigidity.First
import KahlerRigidity.Sheets
import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Biholomorphic isometry in Theorem 1.6

The universal covering projection and the charts supplied by the final
splitting are locally biholomorphic. In particular no description of
the deck transformations is needed as input here.
-/

noncomputable section
namespace KahlerRigidity
open scoped Manifold Topology
variable {n d : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]

/-- Local inverse branches compose. -/
theorem HasHolomorphicSheets.comp {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin n → ℂ) Z] {π : X → Y} {e : Z → X}
    (hπ : HasHolomorphicSheets n π) (he : HasHolomorphicSheets n e)
    (hc : Continuous e) : HasHolomorphicSheets n (π ∘ e) := by
  intro z
  obtain ⟨g,hg,hinv⟩ := hπ (e z)
  obtain ⟨f,hf,hleft⟩ := he z
  have heq : g (π (e z)) = e z := hinv.eq_of_nhds
  refine ⟨f ∘ g, MDifferentiableAt.comp _ ?_ hg, ?_⟩
  · rw [Function.comp_apply, heq]
    exact hf
  · exact ((hinv.comp_tendsto (hc.tendsto z)).fun_comp f).trans hleft

/-- Use the Euclidean metric on the flat factor, and ordinary complex
coordinates for the manifold structure. -/
def fullChart {q : X} (C : ProductCoordinates (holomorphicAlgebra n) q n n) :
    (Fin n → ℂ) → X := fun z => C.chart (C.y₀, WithLp.toLp 2 z)

/-- Conditional first rigidity theorem for the actual algebra of
holomorphic functions on a complex manifold. The inputs on the cover
are the metric lifting, multiplicity and splitting theorems, and the
local holomorphicity properties of the supplied maps. -/
theorem biholomorphic_isometry
    {π : X → Y} (hcov : IsCoveringMap π)
    (hπ : ∀ a b, dist (π a) (π b) ≤ dist a b) (hr : RealizesDistances π)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) π)
    (hs : HasHolomorphicSheets n π)
    {q : X} (hn : 0 < n) (hd : 1 ≤ d)
    {T : (Fin n →₀ ℕ) → (holomorphicAlgebra n (X := X)) →ₗ[ℂ] ℂ} (hT : OrderBound q T)
    (split : ∀ k < n, ∀ C : ProductCoordinates (holomorphicAlgebra n) q n k,
      C.HasExtremal → Nonempty (ProductCoordinates (holomorphicAlgebra n) q n (k+1)))
    (hcharts : ∀ C : ProductCoordinates (holomorphicAlgebra n) q n n,
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fullChart C) ∧
      HasHolomorphicSheets n (fullChart C))
    (hdim : N₂ n d + 1 ≤ Module.finrank ℂ (O n (π q) d)) :
    ∃ E : EuclideanSpace ℂ (Fin n) ≃ᵢ Y, E 0 = π q ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun x => WithLp.ofLp (E.symm x)) := by
  have pull : ∀ f ∈ holomorphicAlgebra n (X := Y), f ∘ π ∈ holomorphicAlgebra n := by
    intro f hf
    exact (show MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f from hf).comp hh
  have htr (C : ProductCoordinates (holomorphicAlgebra n) q n n)
      (τ : (Fin n → ℂ) → (Fin n → ℂ)) (hc : Continuous τ)
      (h : (π ∘ fullChart C) ∘ τ = π ∘ fullChart C) : Differentiable ℂ τ := by
    obtain ⟨he,hse⟩ := hcharts C
    apply mdifferentiable_iff_differentiable.mp
    apply holomorphic_lift (hs.comp hse he.continuous) hc
    rw [h]
    exact hh.comp he
  obtain ⟨E,hE,_,C,hC⟩ := first_rigidity hcov hπ hr pull hn hd hT split htr hdim
  obtain ⟨he,hse⟩ := hcharts C
  refine ⟨E,hE,?_,?_⟩
  · simp_rw [hC]
    exact hh.comp he
  · let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
    refine holomorphic_lift (hs.comp hse he.continuous) (L.continuous.comp E.symm.continuous) ?_
    have eq : (π ∘ fullChart C) ∘ (L ∘ E.symm) = id := by
      funext x
      change π (C.chart (C.y₀,E.symm x)) = x
      rw [← hC, E.apply_symm_apply]
    change MDifferentiable _ _ ((π ∘ fullChart C) ∘ (L ∘ E.symm))
    rw [eq]
    exact mdifferentiable_id

end KahlerRigidity
