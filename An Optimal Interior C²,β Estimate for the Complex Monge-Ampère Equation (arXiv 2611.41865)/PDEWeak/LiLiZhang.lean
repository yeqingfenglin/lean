import PDEWeak.LLZLocalEnergy
import PDEWeak.LLZGradient
import PDEWeak.LLZAssembly
import PDEWeak.LLZDomainConclusion

/-!
# Li–Li–Zhang, Theorem 1.2, and the optimal interior estimate

Theorem 1.2 of Li, Li and Zhang (arXiv:1705.08634) uses α for the
density exponent and β for the gradient exponent. The explicit theorem
`li_li_zhang_theorem_1_2` below uses that convention. The other results
follow arXiv:2611.41865 and put the density exponent last.

The gradient gain used in `llz_approximation_of_calabi` comes from the
Green iteration for weak solutions, independently of the final Hölder
estimate for the Hessian. All comparisons and the derivative bounds for
the smooth models are proved before this application.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section

namespace PDEWeak
variable {n : ℕ} {α β K m L U δ : ℝ}
local notation "X" => ComplexModel n

/-- The polynomial local estimate for the actual Euclidean Laplacian. -/
theorem llz_calabi (hn : 0 < n) : LLZCalabi n :=
  Calabi.of_Q hn (Calabi.local_energy hn)

/-- Smooth comparison functions for all interior centres and all sufficiently
small radii with one common set of constants. -/
theorem llz_approximation (o : X) (hn : 2 ≤ n) (hβ : 0 < β) (hβ1 : β < 1) :
    LLZApproximation o β :=
  llz_approximation_of_calabi o hn hβ hβ1 (llz_calabi (by omega))

/-- The high-exponent input used by the original unit-ball proof. -/
theorem li_li_zhang_interior (o : X) (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1) :
    LiLiZhangInterior o β :=
  li_li_zhang_all o hn hβ hβ1 (fun hn' => llz_approximation o hn' hβ hβ1)

/-- The open-domain form, with the notation of the optimal estimate. -/
theorem li_li_zhang_domain (hn : 0 < n)
    (hα : 1-β/((n:ℝ)*(2+β)-1) < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) : DomainEstimate n α β :=
  (unit_of_llz hβ hα hα1 (li_li_zhang_interior 0 hn hβ hβ1)).domain hβ

/-- Li–Li–Zhang, Theorem 1.2, with the exponents in their original order.
The constant is uniform across all open domains with the stated interior
margin. Taking a smaller positive margin covers every relatively compact
subset. The complex dimension may equal one. -/
theorem li_li_zhang_theorem_1_2 (hn : 0 < n)
    (hα : 0 < α) (hα1 : α < 1)
    (hβ : 1-α/((n:ℝ)*(2+α)-1) < β) (hβ1 : β < 1)
    (hK : 0 ≤ K) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) (hU : 0 ≤ U) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X), (∀ p ∈ s, ball p δ ⊆ Ω) →
      ∀ u f : X → ℝ, BTSolution Ω u f →
      (∀ z ∈ Ω, |u z| + ‖fderiv ℝ u z‖ ≤ U) →
      GradientBound u Ω β K →
      (∀ z ∈ Ω, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * dist y x ^ α) →
      ContDiffOn ℝ 2 u Ω ∧ C2BetaBound u s α C := by
  obtain ⟨hreg,_,hest⟩ := li_li_zhang_domain hn hβ hβ1 hα hα1 K m M L U hK hm hL hU
  obtain ⟨C,hC,hh⟩ := hest δ hδ
  refine ⟨C,hC,?_⟩
  intro Ω s hs u f hu hb hg hf hd
  have h : InteriorData Ω u f β α K m M L U := ⟨hu,hb,hg,hf,hd⟩
  exact ⟨hreg Ω u f h,hh Ω s hs u f h⟩

/-- Theorem 1.1 of arXiv:2611.41865 with the original lower threshold,
including the Lipschitz endpoint for the gradient. -/
theorem interior_c2beta_from_BT (o : X)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 ≤ K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| + ‖fderiv ℝ u z‖ ≤ U) →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      C2BetaBound u (ball o 1) β C := by
  obtain ⟨C,hC,h⟩ := interior_c2beta_of_li_li_zhang o hn hα hα1 hβ hβ1
    (show 0 < K+1 by positivity) hm M hL hU (li_li_zhang_interior o (by omega) hβ hβ1)
  refine ⟨C,hC,?_⟩
  intro u f hs hu hg hf hh
  refine h u f hs hu ⟨hg.diff,?_⟩ hf hh
  intro x hx y hy
  exact (hg.holder _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- The lower-threshold estimate on arbitrary open domains. -/
theorem interior_c2beta_domain (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) : DomainEstimate n α β :=
  interior_domain_of_approx hn hα hα1 hβ hβ1 (llz_approximation 0 hn hβ hβ1)

end PDEWeak
