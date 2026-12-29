import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Regularizing the two parts of an energy defect

The positive part is used in a Caccioppoli test of Bochner's inequality.
The negative part, multiplied by the negative radial cutoff derivative,
is a nonnegative test for weak radial comparison.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CheegerColding



/-- Smooth approximation to the positive part of s−1. -/
def posDefect (δ s : ℝ) : ℝ := (s - 1 + Real.sqrt ((s-1)^2 + δ^2)) / 2

theorem smooth_posDefect {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (posDefect δ) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => s - 1) := contDiff_id.sub contDiff_const
  exact (h.add (((h.pow 2).add contDiff_const).sqrt
    (fun x => (show 0 < (x-1)^2+δ^2 by positivity).ne'))).div_const _

theorem posDefect_data {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    let Q := Real.sqrt ((s-1)^2+δ^2)
    0 ≤ posDefect δ s ∧ posDefect δ s ≤ Q ∧
    0 ≤ posDefect δ s - (s-1) ∧ posDefect δ s - (s-1) ≤ Q ∧
    δ ≤ Q ∧ (deriv (posDefect δ) s) * Q = posDefect δ s ∧
    0 ≤ deriv (posDefect δ) s ∧ deriv (posDefect δ) s ≤ 1 := by
  let Q := Real.sqrt ((s-1)^2+δ^2)
  have hp : 0 < (s-1)^2+δ^2 := by positivity
  have hQ : 0 < Q := Real.sqrt_pos.2 hp
  have hQ₂ : Q^2 = (s-1)^2+δ^2 := Real.sq_sqrt hp.le
  have hz : s-1 ≤ Q := by nlinarith [sq_nonneg δ]
  have hz' : -(s-1) ≤ Q := by nlinarith [sq_nonneg δ]
  have hsmall : δ ≤ Q := by nlinarith [sq_nonneg (s-1)]
  have h₁ : 0 ≤ posDefect δ s := by unfold posDefect; dsimp [Q] at *; linarith
  have h₂ : posDefect δ s ≤ Q := by unfold posDefect; dsimp [Q] at *; linarith
  have h₃ : 0 ≤ posDefect δ s - (s-1) := by unfold posDefect; dsimp [Q] at *; linarith
  have h₄ : posDefect δ s - (s-1) ≤ Q := by unfold posDefect; dsimp [Q] at *; linarith
  have hd : deriv (posDefect δ) s * Q = posDefect δ s := by
    have he : HasDerivAt (fun x : ℝ => x - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have hr : HasDerivAt (fun x : ℝ => (x-1)^2+δ^2) (2*(s-1)) s := by
      simpa only [Pi.pow_apply,Pi.add_apply,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using!
        (he.pow 2).add (hasDerivAt_const s (δ^2))
    have h := (he.add (hr.sqrt hp.ne')).div_const 2
    change HasDerivAt (posDefect δ) _ s at h
    rw [h.deriv]
    unfold posDefect
    dsimp [Q] at *
    field_simp
    ring
  exact ⟨h₁,h₂,h₃,h₄,hsmall,hd,le_of_mul_le_mul_right (by rw [zero_mul,hd]; exact h₁) hQ,
    le_of_mul_le_mul_right (by rw [one_mul,hd]; exact h₂) hQ⟩

end CheegerColding
