import KahlerRigidity.Jets
import KahlerRigidity.Coefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# The weighted model in Proposition 5.1(ii)

The radius is the maximum of 1, the λ-power of the first coordinate norm,
and the sup norm of the remaining coordinates. Thus it is bounded above by
the sum of those three terms and below by one third of the sum.
-/

noncomputable section

namespace KahlerRigidity

open MvPolynomial

variable {σ : Type*} {d : ℕ}

/-- Allowed monomials for λ in the interval in Proposition 5.1. -/
def allowed (σ : Type*) (d : ℕ) : Set (Option σ →₀ ℕ) :=
  {a | weight a < d ∨ (weight a = d ∧ a none = 0)}

/-- Split an allowed exponent into a lower-degree exponent or an exponent
of exact degree d involving only the undistorted coordinates. -/
def allowedEquiv (σ : Type*) (hd : 1 ≤ d) :
    allowed σ d ≃ {a : Option σ →₀ ℕ // weight a ≤ d - 1} ⊕
      {b : σ →₀ ℕ // weight b = d} where
  toFun a := if h : weight a.val < d then Sum.inl ⟨a.val, by omega⟩ else
    Sum.inr ⟨a.val.some, by
      have h' := (show weight a.val < d ∨ _ from a.property).resolve_left h
      have he := weight_split a.val
      omega⟩
  invFun := Sum.elim
    (fun a => ⟨a.val, Or.inl (by have := a.property; omega)⟩)
    (fun b => ⟨b.val.optionElim 0, Or.inr ⟨by
      rw [weight_split, Finsupp.optionElim_apply_none, Finsupp.some_optionElim, zero_add,
        b.property], Finsupp.optionElim_apply_none ..⟩⟩)
  left_inv a := by
    dsimp only
    split
    · rfl
    · next h =>
      have h' := (show weight a.val < d ∨ _ from a.property).resolve_left h
      apply Subtype.ext
      change a.val.some.optionElim 0 = a.val
      rw [← h'.2, Finsupp.optionElim_some]
  right_inv := by
    rintro (a | b)
    · simp [show weight a.val < d by have := a.property; omega]
    · have he : weight (b.val.optionElim 0) = d := by
        rw [weight_split, Finsupp.optionElim_apply_none, Finsupp.some_optionElim, zero_add,
          b.property]
      simp [he]

/-- Dimension count for the allowed support. -/
theorem finrank_allowed (σ : Type*) [Fintype σ] (hd : 1 ≤ d) :
    Module.finrank ℂ (restrictSupport ℂ (allowed σ d)) = N₂ (Fintype.card σ + 1) d := by
  have : Finite {e : Option σ →₀ ℕ // weight e ≤ d-1} :=
    (Finsupp.finite_of_degree_le (σ := Option σ) (d-1)).to_subtype
  have : Finite {a : σ →₀ ℕ // weight a = d} :=
    (Finsupp.finite_of_degree_eq (σ := σ) d).to_subtype
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ (allowed σ d)),
    Nat.card_congr (allowedEquiv σ hd), Nat.card_sum, count_monomials, count_homogeneous,
    Fintype.card_option, ← threshold_eq (by omega) hd, Nat.add_sub_cancel]
  rfl

variable [Fintype σ] {lam : ℝ}

/-- A max radius equivalent to the weighted product growth gauge. -/
def radius (lam : ℝ) (z : Option σ → ℂ) :=
  max 1 (max (‖z none‖ ^ lam) ‖fun i : σ => z (some i)‖)

lemma radius_one_le (lam : ℝ) (z : Option σ → ℂ) : 1 ≤ radius lam z :=
  le_max_left ..

lemma radius_pos (lam : ℝ) (z : Option σ → ℂ) : 0 < radius lam z :=
  zero_lt_one.trans_le (radius_one_le ..)

lemma first_le_radius (lam : ℝ) (z : Option σ → ℂ) : ‖z none‖ ^ lam ≤ radius lam z :=
  le_max_of_le_right (le_max_left ..)

lemma tail_le_radius (lam : ℝ) (z : Option σ → ℂ) :
    ‖fun i : σ => z (some i)‖ ≤ radius lam z :=
  le_max_of_le_right (le_max_right ..)

lemma radius_mul_le (lam : ℝ) (z w : Option σ → ℂ) :
    radius lam (z*w) ≤ radius lam z * radius lam w := by
  refine max_le (one_le_mul_of_one_le_of_one_le (radius_one_le ..) (radius_one_le ..))
    (max_le ?_ ?_)
  · rw [Pi.mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul (first_le_radius ..) (first_le_radius ..)
      (by positivity) (radius_pos ..).le
  · exact (norm_mul_le (fun i : σ => z (some i)) (fun i : σ => w (some i))).trans
      (mul_le_mul (tail_le_radius ..) (tail_le_radius ..) (norm_nonneg _) (radius_pos ..).le)

lemma radius_le_linear (hl : 0 ≤ lam) (hu : lam ≤ 1) (z : Option σ → ℂ) :
    radius lam z ≤ 1 + ‖z‖ := by
  refine max_le (by simp) (max_le ?_ ((pi_norm_comp_le z some).trans (by simp)))
  have h : ‖z none‖ ≤ 1 + ‖z‖ := (norm_le_pi_norm z none).trans (by simp)
  exact (Real.rpow_le_rpow (norm_nonneg _) h hl).trans
    ((Real.rpow_le_rpow_of_exponent_le (by simp) hu).trans_eq (Real.rpow_one _))

/-- Growth space without imposing analyticity. -/
def weighted (σ : Type*) [Fintype σ] (lam : ℝ) (d : ℕ) :
    Submodule ℂ ((Option σ → ℂ) → ℂ) where
  carrier := {f | ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M * radius lam z ^ d}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
    refine ⟨M+N, add_nonneg hM hN, fun z => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf z) (hg z))
  smul_mem' := by
    rintro c f ⟨M, hM, hf⟩
    refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun z => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _)

/-- Dilate the coordinates independently, as in Theorem 3.1. -/
def rescale (u : Option σ → ℂ) (P : MvPolynomial (Option σ) ℂ) :=
  ∑ a ∈ P.support, monomial a (coeff a P * a.prod (fun i m => u i ^ m))

lemma coeff_rescale (u : Option σ → ℂ) (P : MvPolynomial (Option σ) ℂ)
    (a : Option σ →₀ ℕ) :
    coeff a (rescale u P) = eval u (monomial a (coeff a P)) := by
  classical
  rw [rescale, coeff_sum, Finset.sum_eq_single a]
  · simp [eval_monomial]
  · intro b _ hb
    simp [coeff_monomial, hb]
  · intro ha
    simp [notMem_support_iff.mp ha]

omit [Fintype σ] in
lemma eval_rescale (u : Option σ → ℂ) (P : MvPolynomial (Option σ) ℂ)
    (z : Option σ → ℂ) : eval z (rescale u P) = eval (u*z) P := by
  rw [rescale, map_sum, eval_eq (u*z)]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial]
  simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, mul_assoc]

/-- Weighted growth of a polynomial implies the same bound for each monomial.
This removes possible cancellation before testing any radial path. -/
theorem weighted_monomial_of_weighted {P : MvPolynomial (Option σ) ℂ}
    (hp : (fun u => eval u P) ∈ weighted σ lam d) (a : Option σ →₀ ℕ) :
    (fun u => eval u (monomial a (coeff a P))) ∈ weighted σ lam d := by
  have hdeg (u : Option σ → ℂ) : (rescale u P).totalDegree ≤ P.totalDegree := by
    apply totalDegree_finsetSum_le
    intro b hb
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hb)
  have heval (z : Option σ → ℂ) : (fun u => eval z (rescale u P)) ∈ weighted σ lam d := by
    obtain ⟨M, hM, h⟩ := hp
    refine ⟨M * radius lam z ^ d, mul_nonneg hM (pow_nonneg (radius_pos ..).le _), fun u => ?_⟩
    dsimp only
    rw [eval_rescale]
    refine (h _).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (radius lam z)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_pos ..).le (radius_mul_le ..) d) hM
  simpa only [coeff_rescale] using
    coeff_mem_of_eval_mem (weighted σ lam d) (fun u => rescale u P) hdeg heval a

end KahlerRigidity

