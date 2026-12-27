import InteriorCMA.Comparison

/-! # Strict comparison restricted to globally smooth tests -/

set_option autoImplicit false
open Metric
open scoped ContDiff ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak

/-- Strict comparison on compact subballs with globally smooth tests.
The positivity and determinant hypotheses are imposed only on the test ball. -/
def SmoothComparison {n : ℕ} (o : ComplexModel n) (u f : ComplexModel n → ℝ) : Prop :=
  ∀ (x : ComplexModel n) (r : ℝ), 0 < r → closedBall x r ⊆ ball o 1 →
  ∀ ψ : ComplexModel n → ℝ, ContDiff ℝ ∞ ψ →
    (∀ z ∈ closedBall x r, (complexHessian ψ z).PosDef ∧ f z < (complexHessian ψ z).det.re) →
    (∀ z ∈ sphere x r, ψ z ≤ u z) → ψ x ≤ u x

end PDEWeak
