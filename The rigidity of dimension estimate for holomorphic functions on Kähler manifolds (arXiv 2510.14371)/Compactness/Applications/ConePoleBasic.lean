import KahlerRigidity.ChengYauMetric

/-!
# Local holomorphic functions separating a shell from its center
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.ConePotential

variable {X : Type*} [MetricSpace X]

/-- A bounded holomorphic map which vanishes at the center and
separates every point of the indicated closed annulus from it. -/
def ShellFamily (n : ℕ) [ChartedSpace (Fin n → ℂ) X]
    (q : X) (R : ℝ) (N : ℕ) (B : ℝ) : Prop :=
  ∃ F : Fin N → X → ℂ,
    (∀ j, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) (F j) (ball q (R/2))) ∧
    (∀ j, F j q = 0) ∧
    (∀ j, ∀ x ∈ ball q (R/2), ‖F j x‖ ≤ B) ∧
    ∀ x, R/10 ≤ dist q x → dist q x ≤ R/4 → ∃ j, 1 ≤ ‖F j x‖

end CheegerColding.ConePotential
