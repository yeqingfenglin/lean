import PDEWeak.LLZDomain
import PDEWeak.LLZApplicationDisc

/-!
# Open-domain versions of the two interior estimates

In both results β denotes the density exponent, and α the gradient
exponent. In Li–Li–Zhang these two letters are interchanged. We express
a lower bound δ on distance to the boundary by the inclusion of every
open ball of radius δ centred on the subset in the ambient domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β : ℝ}
local notation "X" => ComplexModel n

/-- Twice continuous differentiability on the domain, the interior estimate
on every relatively compact subset and a uniform quantitative form with
a prescribed margin. No bound on the diameter of the domain is needed. -/
def DomainEstimate (n : ℕ) (α β : ℝ) : Prop :=
  ∀ K m M L U : ℝ, 0 ≤ K → 0 < m → 0 ≤ L → 0 ≤ U →
  (∀ Ω : Opens (ComplexModel n), ∀ u f : ComplexModel n → ℝ,
    InteriorData Ω u f α β K m M L U → ContDiffOn ℝ 2 u Ω) ∧
  (∀ (Ω : Opens (ComplexModel n)) (s : Set (ComplexModel n)),
    IsCompact (closure s) → closure s ⊆ Ω →
    ∃ C : ℝ, 0 < C ∧ ∀ u f : ComplexModel n → ℝ, InteriorData Ω u f α β K m M L U →
      C2BetaBound u s β C) ∧
  (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Opens (ComplexModel n)) (s : Set (ComplexModel n)), (∀ p ∈ s, ball p δ ⊆ Ω) →
    ∀ u f : ComplexModel n → ℝ, InteriorData Ω u f α β K m M L U →
      C2BetaBound u s β C)

theorem UnitEstimate.domain (h : UnitEstimate n α β) (hβ : 0 < β) :
    DomainEstimate n α β := by
  intro K m M L U hK hm hL hU
  have hK' : 0 < K+1 := by positivity
  have enlarge {Ω : Opens X} {u f : X → ℝ} (hu : InteriorData Ω u f α β K m M L U) :
      InteriorData Ω u f α β (K+1) m M L U := by
    refine ⟨hu.equation,hu.size,⟨hu.gradient.diff,?_⟩,hu.bounds,hu.holder⟩
    intro x hx y hy
    exact (hu.gradient.holder x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  refine ⟨?_,?_,?_⟩
  · intro Ω u f hu
    exact (interior_c2beta_local Ω hβ hK' hm M hL hU h).1 u f (enlarge hu)
  · intro Ω s hc hs
    obtain ⟨C,hC,hest⟩ := interior_c2beta_on_compact Ω hc hs hβ hK' hm M hL hU h
    exact ⟨C,hC,fun u f hu => hest u f (enlarge hu)⟩
  intro δ hδ
  obtain ⟨C,hC,hest⟩ := interior_c2beta_on_subdomain (half_pos hδ) hβ hK' hm M hL hU h
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hest
  exact ⟨C,hC,fun Ω s hs u f hu => hest Ω s hs u f (enlarge hu)⟩

/-- Li–Li–Zhang, Theorem 1.2, on an arbitrary domain in positive
complex dimension. -/
theorem li_li_zhang_domain_of_approx (hn : 0 < n)
    (hα : 1-β/((n:ℝ)*(2+β)-1) < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (approx : 2 ≤ n → LLZApproximation (0:X) β) :
    DomainEstimate n α β :=
  (unit_of_llz hβ hα hα1 (li_li_zhang_all 0 hn hβ hβ1 approx)).domain hβ

/-- The lower gradient threshold on arbitrary open domains. -/
theorem interior_domain_of_approx (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (approx : LLZApproximation (0:X) β) :
    DomainEstimate n α β :=
  (unit_of_approx hn hα hα1 hβ hβ1 approx).domain hβ

end PDEWeak
