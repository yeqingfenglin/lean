import KahlerRigidity.Conjugation
import KahlerRigidity.PaperAuxiliaryBounds

/-!
# Coefficient induction for Lemma 4.5

Apply the square identity to the real-coordinate derivatives first.
For each fixed real tuple the resulting gradient components have real
coefficients in the complex variables. Split off the first complex
variable. At each descending step the coefficient of degree 2k in
the sum of squares is just the sum of the squares of the coefficients
of degree k. Induction on the other complex variables finishes the step.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped ComplexConjugate

namespace KahlerRigidity.PaperMixed

open CheegerColding.MixedLimit

variable {p q : ℕ} {ι : Type*} {s : Finset ι}

private theorem descending_square {R : Type*} [CommRing R]
    (F : ι → Polynomial R) (hz : ∑ i ∈ s, F i ^ 2 = 0)
    (step : ∀ k, (∑ i ∈ s, ((F i).coeff k) ^ 2) = 0 →
      ∀ i ∈ s, (F i).coeff k = 0) :
    ∀ i ∈ s, F i = 0 := by
  have descend (b : ℕ) (h : ∀ k ≥ b, ∀ i ∈ s, (F i).coeff k = 0) :
      ∀ i ∈ s, F i = 0 := by
    induction b with
    | zero =>
      intro i hi
      ext k
      rw [Polynomial.coeff_zero]
      exact h k (Nat.zero_le k) i hi
    | succ b ih =>
      apply ih
      intro k hk
      rcases hk.eq_or_lt with h'|h'
      · subst k
        apply step b
        have he := congrArg (fun f : Polynomial R => f.coeff (b+b)) hz
        simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at he
        refine Eq.trans (Finset.sum_congr rfl (fun i hi => ?_)) he
        rw [pow_two,pow_two,Polynomial.coeff_mul,
          Finset.sum_eq_single_of_mem (b,b) (by simp)]
        rintro ⟨a,c⟩ hac hne
        have hsum : a + c = b + b := Finset.mem_antidiagonal.mp hac
        rcases show b+1 ≤ a ∨ b+1 ≤ c from by
            by_contra! hk
            exact hne (Prod.ext (by show a = b; omega) (by show c = b; omega)) with ha|hc
        · exact mul_eq_zero_of_left (h a ha i hi) _
        · exact mul_eq_zero_of_right _ (h c hc i hi)
      exact h k h'
  apply descend (s.sup (fun i => (F i).natDegree) + 1)
  intro k hk i hi
  exact Polynomial.coeff_eq_zero_of_natDegree_lt <|
    lt_of_le_of_lt (Finset.le_sup (f:=fun i => (F i).natDegree) hi) hk

/-- Successively remove each complex variable by descending through its degrees. -/
theorem fixed_square_sum (F : ι → MvPolynomial (Fin p) ℂ)
    (hfix : ∀ i ∈ s, conjugateCoeffs (F i) = F i)
    (hz : ∑ i ∈ s, F i ^ 2 = 0) : ∀ i ∈ s, F i = 0 := by
  induction p with
  | zero =>
    intro i hi
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    have h := congrArg (eval z) hz
    rw [map_sum,map_zero] at h
    have he (j) (hj : j ∈ s) :
        eval z (F j ^ 2) = (Complex.normSq (eval z (F j)) : ℂ) := by
      have hc := eval_conjugateCoeffs (F j) z fun k => Fin.elim0 k
      rw [hfix _ hj] at hc
      rw [map_pow,pow_two,← Complex.mul_conj,← hc]
    rw [Finset.sum_congr rfl he,← Complex.ofReal_sum,Complex.ofReal_eq_zero] at h
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h i hi)
  | succ p ih =>
    let G i := MvPolynomial.finSuccEquiv ℂ p (F i)
    have hg : ∑ i ∈ s, G i ^ 2 = 0 := by
      simpa only [map_sum,map_pow,map_zero] using congrArg (MvPolynomial.finSuccEquiv ℂ p) hz
    have hs (k : ℕ) (i) (hi : i ∈ s) :
        conjugateCoeffs ((G i).coeff k) = (G i).coeff k := by
      ext m
      rw [conjugateCoeffs,coeff_map]
      simp only [G,finSuccEquiv_coeff_coeff]
      rw [← coeff_map]
      exact congrArg (coeff _) (hfix i hi)
    intro i hi
    apply (MvPolynomial.finSuccEquiv ℂ p).injective
    rw [map_zero]
    exact descending_square G hg (fun k => ih (fun j => (G j).coeff k) (hs k)) i hi

local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ

/-- Fix the real tuple but keep the complex variables formal. -/
def specializeReal (p : ℕ) (x : Y) :
    MvPolynomial (Fin p ⊕ Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin p) ℂ :=
  aeval (Sum.elim X (fun i => C (x i : ℂ)))

theorem eval_specializeReal (P : Q) (z : V) (x : Y) :
    eval z (specializeReal p x P) = mixedEval z x P := by
  have he : (eval z).comp (specializeReal p x).toRingHom = (mixedEval z x).toRingHom := by
    ext i
    · simp [specializeReal,mixedEval]
    · cases i <;> simp [specializeReal,mixedEval]
  exact DFunLike.congr_fun he P

theorem conjugate_specializeReal (P : Q) (x : Y) :
    conjugateCoeffs (specializeReal p x P) = specializeReal p x (conjugateCoeffs P) := by
  have he : (MvPolynomial.map (starRingEnd ℂ)).comp (specializeReal p x).toRingHom =
      (specializeReal p x).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ)) := by
    ext i
    · simp [specializeReal]
    · cases i <;> simp [specializeReal]
  exact DFunLike.congr_fun he P

/-- The coefficient argument in the proof of Lemma 4.5, applied to
the identity Δₓ(h²) − 2hΔₓh = 2 ∑ⱼ (∂ⱼh)² before specializing x. -/
theorem independent_by_coefficients {P : Q}
    (hh : lap (realVariables p q) P = 0)
    (hsq : lap (realVariables p q) (P^2) = 0)
    (hT : conjugateCoeffs P = P) :
    Disjoint (realVariables p q) P.vars := by
  apply Finset.disjoint_left.mpr
  intro i hi
  apply notMem_vars_of_pderiv_zero
  apply zero_of_mixed_zero
  intro z x
  let F j := specializeReal p x (pderiv j P)
  have hfix (j) (_ : j ∈ realVariables p q) : conjugateCoeffs (F j) = F j := by
    unfold F
    rw [conjugate_specializeReal,conjugateCoeffs,← pderiv_map,← conjugateCoeffs,hT]
  have hz : ∑ j ∈ realVariables p q, F j ^ 2 = 0 := by
    simpa only [map_sum,map_pow,map_zero] using
      congrArg (specializeReal p x) (isotropic_gradient hh hsq)
  rw [← eval_specializeReal]
  change eval z (F i) = 0
  rw [fixed_square_sum F hfix hz i hi,map_zero]

end KahlerRigidity.PaperMixed
