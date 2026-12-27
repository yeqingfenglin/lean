import PshLines.FirstPass.SmoothPshHessian

/-!
# The local Calabi estimate used in the comparison argument
-/
set_option autoImplicit false
open Metric Laplacian
open scoped ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
namespace PDEWeak

/-- For constant determinant, two-sided trace bounds control the
Laplacian and its oscillation with polynomial dependence. -/
def LLZCalabi (n : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ M b : ℝ, 1 ≤ M →
    ∀ v : ComplexModel n → ℝ, ContDiff ℝ ∞ v →
    (∀ x ∈ ball 0 (1/4), (complexHessian v x).PosDef ∧
      (complexHessian v x).det.re = b) →
    (∀ x ∈ closedBall 0 (1/8), (complexHessian v x).trace.re ≤ M ∧
      ((complexHessian v x)⁻¹).trace.re ≤ M) →
    (∀ x ∈ closedBall 0 (1/16), |Δ v x - Δ v 0| ≤ C*M^N*‖x‖) ∧
      |Δ v 0| ≤ C*M^N

end PDEWeak
