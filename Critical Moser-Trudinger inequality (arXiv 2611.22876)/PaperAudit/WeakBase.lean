import DiscRadial

/-! Uniform approximation of a disc solution and its Laplacian. -/

set_option autoImplicit false
open KEBall
open scoped ContDiff Laplacian

namespace PaperAudit.Disc

structure ApproxEquation (μ : ℝ) (u : E 1 → ℝ) : Prop where
  positive : 0 < μ
  cont : Continuous u
  boundary : ∀ x ∈ unitSphere 1, u x = 0
  approx : ∀ ε : ℝ, 0 < ε → ∃ p : E 1 → ℝ, ContDiff ℝ ∞ p ∧
    (∀ x ∈ closedUnitBall 1, |p x - u x| ≤ ε) ∧
    ∀ x ∈ unitBall 1, |Δ p x - 4 * μ * Real.exp (-u x)| ≤ ε

end PaperAudit.Disc
