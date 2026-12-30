import KahlerRigidity.PaperStatementsReal

/-!
# Equality of the numerical order and the real growth degree

The formulation of Theorem 2.5 below uses the two numbers of
Definitions 2.1 and 2.2 directly.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KahlerRigidity.KahlerFactor

universe u

/-- Theorem 2.5. A nonconstant polynomial-growth function whose order
equals its degree splits off a holomorphic isometric complex line. -/
theorem theorem_2_5_of_equality {n : ℕ} (Y : KahlerFactor.{u} n)
    (f : holomorphicAlgebra n (X := Y.X)) (hg : (exponents Y.p f.val).Nonempty)
    (hne : ∃ x, f.val x ≠ f.val Y.p)
    (he : (Y.coords.vanishingOrder f : ℝ) = sInf (exponents Y.p f.val)) :
    Nonempty (Split Y (n-1)) := by
  have hf : f ≠ 0 := by
    obtain ⟨x,hx⟩ := hne
    exact fun h => hx (by rw [h]; rfl)
  exact Y.theorem_2_5_of_degree_eq_order f hg hne
    (Y.coords.hasOrder_vanishingOrder Y.bound hf hg) he.symm

end KahlerRigidity.KahlerFactor
