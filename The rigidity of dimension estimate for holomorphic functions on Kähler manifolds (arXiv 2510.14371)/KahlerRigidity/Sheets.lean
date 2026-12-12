import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! Lifting holomorphic maps through local holomorphic inverse branches. -/

namespace KahlerRigidity

open scoped Manifold Topology
open Filter

/-- Near every x the projection admits an inverse branch holomorphic at π x.
Only the germ of the inverse at π x matters. -/
def HasHolomorphicSheets (n : ℕ) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y] (π : X → Y) : Prop :=
  ∀ x, ∃ g : Y → X, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g (π x) ∧
    g ∘ π =ᶠ[𝓝 x] id

variable {n : ℕ} {X Y Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
  [ChartedSpace (Fin n → ℂ) Z]

/-- A continuous lift is holomorphic whenever its composition with the
projection is holomorphic. The argument only needs local inverse germs. -/
theorem holomorphic_lift {π : X → Y} {f : Z → X}
    (hs : HasHolomorphicSheets n π) (hc : Continuous f)
    (hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (π ∘ f)) :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) f := by
  intro z
  obtain ⟨g, hg, he⟩ := hs (f z)
  apply (MDifferentiableAt.comp z hg (hh z)).congr_of_eventuallyEq
  exact (he.comp_tendsto (hc.tendsto z)).symm

end KahlerRigidity

