import KahlerRigidity.Dimension
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Real polynomial limits from a scale-invariant derivative estimate

On Euclidean space, polynomial growth and an interior estimate at order
`d + 1` force the derivative of that order to vanish at every point.
Taylor's formula on radial lines then gives one complex polynomial in the
real coordinates. The interior estimate is a separate analytic input.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MvPolynomial
open scoped ContDiff

variable {k d : ℕ} {F : EuclideanSpace ℝ (Fin k) → ℂ}

/-- Only the derivative estimate of order `d + 1` on large balls is needed. -/
def InteriorDerivativeBound (d : ℕ) (F : EuclideanSpace ℝ (Fin k) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ R B : ℝ, 1 ≤ R → 0 ≤ B →
    (∀ y, dist x y ≤ R → ‖F y‖ ≤ B) →
    ‖iteratedFDeriv ℝ (d+1) F x‖ ≤ C * B / R^(d+1)

theorem InteriorDerivativeBound.vanish (hest : InteriorDerivativeBound d F)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M * (2 + ‖x‖)^d)
    (x : EuclideanSpace ℝ (Fin k)) : iteratedFDeriv ℝ (d+1) F x = 0 := by
  obtain ⟨C,_,hc⟩ := hest
  obtain ⟨M,hM,hg⟩ := hg
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  obtain ⟨R,hR⟩ := exists_gt (max 1 (C * (M * (3 + ‖x‖)^d) / ‖iteratedFDeriv ℝ (d+1) F x‖))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  have hr : 0 < R := zero_lt_one.trans h₁
  have hb (y : EuclideanSpace ℝ (Fin k)) (hy : dist x y ≤ R) :
      ‖F y‖ ≤ M * (3 + ‖x‖)^d * R^d := by
    refine (hg y).trans ?_
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hM
    apply pow_le_pow_left₀ (by positivity)
    have h := dist_triangle (0 : EuclideanSpace ℝ (Fin k)) x y
    rw [dist_zero_left, dist_zero_left] at h
    nlinarith [norm_nonneg x]
  have h := (le_div_iff₀ (pow_pos hr _)).mp (hc x R _ h₁.le (by positivity) hb)
  apply h.not_gt
  calc
    C * (M * (3 + ‖x‖)^d * R^d) = C * (M * (3 + ‖x‖)^d) * R^d := (mul_assoc ..).symm
    _ < R * ‖iteratedFDeriv ℝ (d+1) F x‖ * R^d :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp h₂) (pow_pos hr _)
    _ = ‖iteratedFDeriv ℝ (d+1) F x‖ * R^(d+1) := by rw [pow_succ]; ring

/-- Real multilinear forms with complex values yield polynomials on the real locus. -/
theorem real_diagonal_polynomial {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin k)) ℂ) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ n ∧
      ∀ x : EuclideanSpace ℝ (Fin k), eval (fun j => (x j : ℂ)) P = L (fun _ => x) := by
  classical
  let B := EuclideanSpace.basisFun (Fin k) ℝ
  let term (u : Fin n → Fin k) : MvPolynomial (Fin k) ℂ :=
    (∏ i, X (u i)) * C (L (fun i => B (u i)))
  refine ⟨∑ u, term u, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_finsetProd _ _).trans (by simp)
  · intro x
    have hx : (∑ j, x j • B j) = x := B.sum_repr x
    have he := L.toMultilinearMap.map_sum (α := fun _ => Fin k) (fun _ j => x j • B j)
    simp only [hx] at he
    rw [map_sum]
    refine Eq.trans ?_ he.symm
    apply Finset.sum_congr rfl
    intro u _
    rw [MultilinearMap.map_smul_univ]
    simp [term, Complex.real_smul]

/-- Taylor's formula for an entire real-variable function with a vanishing high derivative. -/
theorem real_polynomial_of_derivative_zero (hd : ContDiff ℝ (d+1 : ℕ) F)
    (hz : ∀ x, iteratedFDeriv ℝ (d+1) F x = 0) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ x : EuclideanSpace ℝ (Fin k), eval (fun j => (x j : ℂ)) P = F x := by
  choose Q hdeg heval using fun n => real_diagonal_polynomial (iteratedFDeriv ℝ n F 0)
  refine ⟨∑ n ∈ Finset.range (d+1), C (n.factorial : ℂ)⁻¹ * Q n, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro n hn
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (hdeg n).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  · intro x
    let l := (ContinuousLinearMap.id ℝ ℝ).smulRight x
    have hl (t : ℝ) : l t = t • x := rfl
    have hdiff : ContDiff ℝ (d+1 : ℕ) (F ∘ l) := hd.comp l.contDiff
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
    have h₀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin (d+1) (F ∘ l) (Set.Icc 0 1) t‖ ≤ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hdiff.contDiffAt ht,
        iteratedDeriv_eq_iteratedFDeriv, l.iteratedFDeriv_comp_right hd _ le_rfl, hz]
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hrem := taylor_mean_remainder_bound (n := d) zero_le_one
      (by simpa only [Nat.cast_add, Nat.cast_one] using hdiff.contDiffOn)
      (Set.right_mem_Icc.mpr zero_le_one) h₀
    rw [zero_mul,zero_div,norm_le_zero_iff,sub_eq_zero,Function.comp_apply,hl,one_smul,
      taylor_within_apply] at hrem
    rw [hrem,map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hle : n ≤ (↑(d+1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (Finset.mem_range.mp hn).le
    rw [map_mul,eval_C,heval,iteratedDerivWithin_eq_iteratedDeriv hu
      (hdiff.of_le hle).contDiffAt (Set.left_mem_Icc.mpr zero_le_one),
      iteratedDeriv_eq_iteratedFDeriv, l.iteratedFDeriv_comp_right hd _ hle]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,hl,Complex.real_smul]

/-- Polynomiality of a scalar Euclidean limit, with its total degree bound. -/
theorem real_polynomial_of_growth (hd : ContDiff ℝ (d+1 : ℕ) F)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M * (2 + ‖x‖)^d)
    (hest : InteriorDerivativeBound d F) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ x : EuclideanSpace ℝ (Fin k), eval (fun j => (x j : ℂ)) P = F x :=
  real_polynomial_of_derivative_zero hd (hest.vanish hg)

end KahlerRigidity.CheegerColding
