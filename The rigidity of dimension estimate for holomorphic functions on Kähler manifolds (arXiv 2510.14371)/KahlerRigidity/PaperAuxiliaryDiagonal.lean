import KahlerRigidity.PaperAuxiliaryEuclidean
import KahlerRigidity.Coefficients

/-!
# The coefficient comparison in Step 2 of the proof of Theorem 3.3

With diagonal linear part λ and a fixed vector b, consider the polynomial
family P(t,x) = f(x+t b). For each multi-index a the corresponding coefficient
r(t) satisfies λ^a r(t+1) = r(t). Comparison of leading coefficients forces
λ^a = 1 whenever r is nonzero. This avoids indexing the two blocks separately.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

namespace PaperDeck

variable {σ : Type*} {d : ℕ}

def diagonal (l : σ → ℂ) (P : MvPolynomial σ ℂ) :=
  ∑ a ∈ P.support, monomial a (coeff a P * a.prod (fun i k => l i ^ k))

theorem coeff_diagonal (l : σ → ℂ) (P : MvPolynomial σ ℂ) (a : σ →₀ ℕ) :
    coeff a (diagonal l P) = coeff a P * a.prod (fun i k => l i ^ k) := by
  classical
  rw [diagonal, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb]
  · intro ha
    simp [notMem_support_iff.mp ha]

theorem eval_diagonal (l : σ → ℂ) (P : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval z (diagonal l P) = eval (l*z) P := by
  rw [diagonal, map_sum, eval_eq (l*z)]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial]
  simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, mul_assoc]

open Polynomial in
theorem leading_comparison (q : Polynomial ℂ) (c : ℂ)
    (h : ∀ t : ℂ, q.eval (t+1) * c = q.eval t) :
    ∀ t : ℂ, q.eval t * c = q.eval t := by
  by_cases hq : q = 0
  · simp [hq]
  have he : q.comp (Polynomial.X + Polynomial.C 1) * Polynomial.C c = q := by
    apply Polynomial.funext
    intro t
    simpa [Polynomial.eval_comp] using h t
  have hl := congrArg Polynomial.leadingCoeff he
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
    Polynomial.leadingCoeff_X_add_C,one_pow,mul_one,Polynomial.leadingCoeff_C] at hl
  have hc := mul_left_cancel₀ (mt Polynomial.leadingCoeff_eq_zero.mp hq)
    (hl.trans (mul_one _).symm)
  simp [hc]

private def univariate : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ∃ q : Polynomial ℂ, ∀ t, q.eval t = f t}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,by simp [hp,hq]⟩
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    exact ⟨Polynomial.C c * p,by simp [hp]⟩

private theorem restriction_to_line (P : MvPolynomial σ ℂ) (b x : σ → ℂ) :
    (fun t : ℂ => eval (x + t • b) P) ∈ univariate := by
  let g (i : σ) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (b i)
  refine ⟨eval₂Hom Polynomial.C g P, fun t => ?_⟩
  have hh : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C g) =
      eval (x + t • b) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp [g]
      exact mul_comm _ _
  exact DFunLike.congr_fun hh P

/-- Polynomial dependence of the coefficients of the translated polynomial. -/
theorem translated_coeff_polynomial [Finite σ] {f : (σ → ℂ) → ℂ} {b : σ → ℂ}
    (P : ℂ → MvPolynomial σ ℂ) (hp : ∀ t, (P t).totalDegree ≤ d)
    (he : ∀ (t : ℂ) (x : σ → ℂ), eval x (P t) = f (x + t • b))
    (a : σ →₀ ℕ) : ∃ q : Polynomial ℂ, ∀ t, q.eval t = coeff a (P t) := by
  apply coeff_mem_of_eval_mem univariate P hp _ a
  intro z
  have hz (x : σ → ℂ) : eval x (P 0) = f x := by simpa using he 0 x
  have hm := restriction_to_line (P 0) b z
  simp only [hz] at hm
  simpa only [he] using hm

/-- Every multi-index carrying a nonzero coefficient has unit multiplier. -/
theorem coefficient_claim [Finite σ] {f : (σ → ℂ) → ℂ} {l b : σ → ℂ} (hb : l*b = b)
    (hi : ∀ z, f (l*z+b) = f z)
    (P : ℂ → MvPolynomial σ ℂ) (hp : ∀ t, (P t).totalDegree ≤ d)
    (he : ∀ (t : ℂ) (x : σ → ℂ), eval x (P t) = f (x + t • b))
    (a : σ →₀ ℕ) (t : ℂ) :
    coeff a (P t) * a.prod (fun i k => l i ^ k) = coeff a (P t) := by
  have hd (u : ℂ) : diagonal l (P (u+1)) = P u := by
    apply MvPolynomial.funext
    intro z
    rw [eval_diagonal,he,he,← hi (z + u • b),mul_add,mul_smul_comm,hb,add_smul,one_smul,
      add_assoc]
  obtain ⟨q,hq⟩ := translated_coeff_polynomial P hp he a
  rw [← hq]
  refine leading_comparison q _ (fun u => ?_) t
  rw [hq,hq,← coeff_diagonal,hd]

variable [Fintype σ]

/-- Step 2 of Theorem 3.3, with the stronger conclusion of invariance along
the entire complex line in the translation direction. -/
theorem diagonal_translation {f : (σ → ℂ) → ℂ} {l b : σ → ℂ} (hb : l*b = b)
    (hi : ∀ z, f (l*z+b) = f z) (hf : Differentiable ℂ f) (hg : HasGrowth 0 d f) :
    ∀ z (t : ℂ), f (z + t • b) = f z := by
  have hg' (v : σ → ℂ) : HasGrowth v d f := by
    have h : f ∈ growthSpace ⊤ 0 d := ⟨Submodule.mem_top,hg⟩
    rw [CheegerColding.growthSpace_center_eq _ _ v] at h
    exact h.2
  have hP (t : ℂ) : ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ d ∧
      ∀ z, eval z P = f (z + t • b) := by
    apply polynomial_of_differentiable_growth
      (hf.comp (differentiable_id.add (differentiable_const (t • b))))
    have h : Isometry (fun z : σ → ℂ => z + t • b) :=
      Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)
    exact (hg' (t • b)).comp_lipschitz h.lipschitz (zero_add _)
  choose P hp he using hP
  have hstep (u : ℂ) : P (u+1) = P u := by
    have hd : diagonal l (P (u+1)) = P (u+1) := by
      ext a
      rw [coeff_diagonal,coefficient_claim hb hi P hp he]
    apply MvPolynomial.funext
    intro z
    rw [← hd,eval_diagonal,he,he,← hi (z + u • b),mul_add,mul_smul_comm,hb,
      add_smul,one_smul,add_assoc]
  intro z t
  have hk (k : ℕ) : P (k : ℂ) = P 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,hstep,ih]
  have hz (x : σ → ℂ) : eval x (P 0) = f x := by simpa using he 0 x
  obtain ⟨q,hq⟩ := restriction_to_line (P 0) b z
  change ∀ u : ℂ, q.eval u = eval (z + u • b) (P 0) at hq
  have hq' : q = Polynomial.C (f z) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective
      (Nat.cast_injective (R:=ℂ))).mono ?_
    rintro _ ⟨k,rfl⟩
    rw [Set.mem_ofPred_eq,hq,hz,← he,hk,hz,Polynomial.eval_C]
  rw [← hz (z+t • b),← hq,hq',Polynomial.eval_C]

end PaperDeck

end KahlerRigidity
