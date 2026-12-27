import PDEWeak.LLZEndpointStep

/-!
# The full density exponent from a preliminary positive exponent

A finite number of applications of the frozen equation suffices. At
each induction step the smaller target exponent is half the final
one, and the intermediate ball is chosen halfway to the outer radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {β γ m L U D B : ℝ}
local notation "X" => ComplexModel n

namespace Endpoint

theorem iterate (o : X) (hn : 0 < n) (hβ1 : β < 1) (hγ : 0 < γ) (hm : 0 < m)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hB : 0 ≤ B) (hD : 0 < D) (k : ℕ) :
    ∀ a s : ℝ, 0 < a → a ≤ β → a ≤ 2^k * γ → 1 ≤ s → s < 9/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ u : X → ℝ, Equation u o β m L U B →
        Seminorm u o (9/8) γ D → Seminorm u o s a C := by
  induction k with
  | zero =>
    intro a s ha haβ hag hs hs'
    simp only [pow_zero, one_mul] at hag
    exact improve o hn hβ1 hγ ha haβ (by linarith) hm hL hU hB hD hs hs' le_rfl
  | succ k ih =>
    intro a s ha haβ hag hs hs'
    rw [pow_succ] at hag
    let S := (s + 9/8)/2
    have hsS : s < S := by unfold S; linarith
    have hS : S < 9/8 := by unfold S; linarith
    obtain ⟨C,hC,h⟩ := ih (a/2) S (half_pos ha) (by linarith) (by linarith)
      (hs.trans hsS.le) hS
    obtain ⟨T,hT,ht⟩ := improve o hn hβ1 (half_pos ha) ha haβ (by linarith)
      hm hL hU hB hC hs hsS hS.le
    exact ⟨T,hT,fun u hu hh => ht u hu (h u hu hh)⟩

end Endpoint

open Endpoint

theorem llz_endpoint (o : X)
    (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hm : 0 < m)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, BTSolution ⟨ball o (9/8),isOpen_ball⟩ u f →
      (∀ x ∈ ball o (9/8), |u x| + ‖fderiv ℝ u x‖ ≤ U) →
      (∀ x ∈ ball o (9/8), m ≤ f x) →
      (∀ x ∈ ball o (9/8), ∀ y ∈ ball o (9/8), |f x-f y| ≤ L * dist y x ^ β) →
      ContDiffOn ℝ 2 u (ball o (9/8)) →
      (∀ x ∈ ball o (9/8), ∀ y ∈ ball o (9/8),
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ D * dist y x ^ γ) →
      ContDiffOn ℝ 2 u (ball o 1) ∧ ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * dist y x ^ β := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (β/γ) (by norm_num : (1:ℝ) < 2)
  have hB : 0 ≤ 5*U + 2*D + D*(9/8:ℝ)^γ := by positivity
  obtain ⟨C,hC,h⟩ := Endpoint.iterate o hn hβ1 hγ hm hL hU hB hD k β 1 hβ le_rfl
    ((div_lt_iff₀ hγ).mp hk).le le_rfl (by norm_num)
  refine ⟨C,hC,?_⟩
  intro u f hsol hsize hmin hf hu hh
  exact ⟨hu.mono (ball_subset_ball (by norm_num)),
    h u (equation_of_BT hn hβ hγ hm hU hD hsol hsize hmin hf hu hh) hh⟩

end PDEWeak
