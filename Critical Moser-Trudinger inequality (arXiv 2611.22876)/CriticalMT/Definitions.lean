import KEBall.CegrellExponential

/-! # The power-exponential functional on the unit ball -/

set_option autoImplicit false

open MeasureTheory KEBall
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

/-- Normalized volume integral of `exp(a (-u)^((n+1)/n))`. For nonpositive
potentials the use of extended values retains the value `∞` at poles when
`a > 0`. The dimensionless critical coefficient is `n` in the KE-ball
normalization of the energy. -/
noncomputable def criticalIntegral {n : ℕ} (a : ℝ) (u : ComplexModel n → EReal) : ℝ≥0∞ :=
  ∫⁻ x in unitBall n, EReal.exp ((a : EReal) *
    ((((-u (complexCoordinates n x)).toENNReal ^ (((n : ℝ) + 1) / n)) : ℝ≥0∞) : EReal))
    ∂volume0 n

end CriticalMT
