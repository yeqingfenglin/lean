import CriticalMT.MeanField

set_option autoImplicit false

open KEBall KEBall.Paper20261016

namespace PaperAudit

/-- Proposition 4.2 of arXiv:2611.22876v2 in complex dimension at least two.
On the unit sphere the outward unit normal at `x` is `x` itself. -/
theorem boundary_normal {n : ℕ} {Λ : ℝ} {u : E n → ℝ}
    (hn : 2 ≤ n) (hu : CriticalMT.MeanField.Solution Λ u) :
    ∀ x ∈ unitSphere n, fderiv ℝ u x x = Λ ^ (1 / (n : ℝ)) / Real.pi := by
  obtain ⟨t, ht, _, _, hslope⟩ := hu.2.exists_constant_boundarySlope hn
  have hm : (2 * Real.pi)^n * mongeAmpereMass n u = Λ :=
    CriticalMT.MeanField.mass_eq hu
  rw [(actual_mass_of_constant_slope hn hu.2 ht hslope).2, ← mul_pow] at hm
  intro x hx
  rw [← hm, one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have hs : fderiv ℝ u x x / 2 = t := hslope x hx
  rw [← hs]
  field_simp

end PaperAudit

#print axioms PaperAudit.boundary_normal
