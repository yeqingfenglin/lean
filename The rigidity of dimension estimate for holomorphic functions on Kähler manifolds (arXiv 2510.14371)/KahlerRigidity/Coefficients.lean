import KahlerRigidity.Dimension
import KahlerRigidity.Growth
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# The coefficient estimate in Theorem 3.1

A finite-dimensional interpolation argument proves Steps 3–4 simultaneously.
Every coefficient on the degree-bounded polynomial space lies in the span
of evaluations. Apply this fact to the polynomials in the Euclidean variables
after dilating those variables by `1 + dist p y`.
-/

noncomputable section

namespace KahlerRigidity

open MvPolynomial

variable {σ Y : Type*} {d : ℕ}

/-- A fixed linear subspace of scalar functions containing all the evaluations
also contains each coefficient function. This works for arbitrary parameter sets. -/
theorem coeff_mem_of_eval_mem [Finite σ] (U : Submodule ℂ (Y → ℂ))
    (P : Y → MvPolynomial σ ℂ) (hd : ∀ y, (P y).totalDegree ≤ d)
    (he : ∀ z : σ → ℂ, (fun y => eval z (P y)) ∈ U) (a : σ →₀ ℕ) :
    (fun y => coeff a (P y)) ∈ U := by
  let B := restrictTotalDegree σ ℂ d
  let Q (y : Y) : B := ⟨P y, (mem_restrictTotalDegree _ _ _).mpr (hd y)⟩
  let L (z : σ → ℂ) : B →ₗ[ℂ] ℂ := (aeval z).toLinearMap.comp B.subtype
  let K : B →ₗ[ℂ] ℂ := (lcoeff ℂ a).comp B.subtype
  have hK : K ∈ Submodule.span ℂ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hz : f.val = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_zero]
      exact ((Submodule.mem_iInf _).mp hf z : L z f = 0)
    exact show coeff a f.val = 0 by rw [hz, coeff_zero]
  change (fun y => K (Q y)) ∈ U
  clear_value K
  induction hK using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    exact he z
  | zero => exact U.zero_mem
  | add f g _ _ hf hg => exact U.add_mem hf hg
  | smul c f _ hf => exact U.smul_mem c hf

/-- Substitution of `c • z` into a polynomial. -/
def dilate (c : ℂ) (P : MvPolynomial σ ℂ) :=
  ∑ a ∈ P.support, monomial a (coeff a P * c ^ weight a)

lemma coeff_dilate (c : ℂ) (P : MvPolynomial σ ℂ) (a : σ →₀ ℕ) :
    coeff a (dilate c P) = coeff a P * c ^ weight a := by
  classical
  rw [dilate, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb]
  · intro ha
    simp [notMem_support_iff.mp ha]

lemma degree_dilate (c : ℂ) (P : MvPolynomial σ ℂ) :
    (dilate c P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro a ha
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree ha)

lemma eval_dilate (c : ℂ) (P : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval z (dilate c P) = eval (c • z) P := by
  rw [dilate, map_sum, eval_eq (c • z)]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, weight, Finsupp.sum, Finsupp.prod, mul_assoc]

variable [PseudoMetricSpace Y]

/-- Sharp growth loss for a coefficient of a polynomial family with a joint bound.
The norm on the coordinates is the finite sup norm. -/
theorem coefficient_growth [Fintype σ] (p : Y) (P : Y → MvPolynomial σ ℂ)
    (hd : ∀ y, (P y).totalDegree ≤ d)
    (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : Y) (z : σ → ℂ),
      ‖eval z (P y)‖ ≤ M * (1 + dist p y + ‖z‖)^d)
    (a : σ →₀ ℕ) (ha : weight a ≤ d) :
    HasGrowth p (d - weight a) (fun y => coeff a (P y)) := by
  obtain ⟨M, hM, bound⟩ := h
  let R (y : Y) := 1 + dist p y
  have hR (y : Y) : 0 < R y := by unfold R; positivity
  let Q (y : Y) := dilate (R y) (P y)
  have hQ (y : Y) : (Q y).totalDegree ≤ d := (degree_dilate _ _).trans (hd y)
  have hEval (z : σ → ℂ) : (fun y => eval z (Q y)) ∈ growth p d := by
    refine ⟨M * (1 + ‖z‖)^d, by positivity, fun y => ?_⟩
    dsimp only [Q]
    rw [eval_dilate]
    refine (bound y _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR y)]
    change M * (R y + R y * ‖z‖)^d ≤ M * (1 + ‖z‖)^d * (R y)^d
    rw [show R y + R y * ‖z‖ = (1 + ‖z‖) * R y by ring, mul_pow, mul_assoc]
  obtain ⟨N, hN, hcoeff⟩ := coeff_mem_of_eval_mem (growth p d) Q hQ hEval a
  refine ⟨N, hN, fun y => ?_⟩
  have H := hcoeff y
  dsimp only [Q] at H
  rw [coeff_dilate, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR y)] at H
  apply le_of_mul_le_mul_right _ (pow_pos (hR y) (weight a))
  change ‖coeff a (P y)‖ * R y ^ weight a ≤ N * R y ^ (d - weight a) * R y ^ weight a
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  exact H

end KahlerRigidity

