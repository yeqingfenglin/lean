import KahlerRigidity.Dimension
import KahlerRigidity.Growth
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Theorem 2.7: entire functions of polynomial growth in several variables

Restrict to each complex line through zero. The one-variable Cauchy estimate
annihilates every derivative above the growth order. The chain rule identifies
each remaining term with the diagonal of a continuous multilinear map.
Expanding in the coordinate basis gives a genuine multivariate polynomial.
-/

noncomputable section
namespace KahlerRigidity

open MvPolynomial

private theorem high_derivative_zero {g : ℂ → ℂ} {n d : ℕ} {M : ℝ}
    (h : Differentiable ℂ g) (hd : d < n)
    (hb : ∀ t : ℂ, 1 ≤ ‖t‖ → ‖g t‖ ≤ M * ‖t‖ ^ d) :
    iteratedDeriv n g 0 = 0 := by
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  obtain ⟨R, hR⟩ := exists_gt (max 1 ((n.factorial : ℝ) * M / ‖iteratedDeriv n g 0‖))
  have h₁ := (max_lt_iff.mp hR).1
  have h₂ := (div_lt_iff₀ hpos).mp (max_lt_iff.mp hR).2
  have hp : 0 < R := zero_lt_one.trans h₁
  have hc : ‖iteratedDeriv n g 0‖ ≤ n.factorial * (M * R ^ d) / R ^ n := by
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hp h.diffContOnCl
    intro z hz
    have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    rw [← hz']
    exact hb z (hz'.symm ▸ h₁.le)
  have h₃ := (le_div_iff₀ (pow_pos hp n)).mp hc
  apply h₃.not_gt
  calc
    (n.factorial : ℝ) * (M * R ^ d) = (n.factorial * M) * R ^ d := (mul_assoc ..).symm
    _ < (R * ‖iteratedDeriv n g 0‖) * R ^ d := mul_lt_mul_of_pos_right h₂ (pow_pos hp _)
    _ = ‖iteratedDeriv n g 0‖ * R ^ (d+1) := by rw [pow_succ]; ring
    _ ≤ ‖iteratedDeriv n g 0‖ * R ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁.le hd) hpos.le

variable {σ : Type*} [Fintype σ]

/-- Diagonal of a multilinear form as a coordinate polynomial. -/
private theorem diagonal_polynomial {n : ℕ}
    (F : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ n ∧ ∀ z, eval z P = F (fun _ => z) := by
  classical
  let B := Pi.basisFun ℂ σ
  let term (u : Fin n → σ) : MvPolynomial σ ℂ :=
    (∏ i, X (u i)) * C (F (fun i => B (u i)))
  refine ⟨∑ u, term u, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (totalDegree_finsetProd _ _).trans (by simp)
  · intro z
    have hz : (∑ j, z j • B j) = z := by simpa [B] using B.sum_repr z
    have he := F.toMultilinearMap.map_sum (α := fun _ => σ) (fun _ j => z j • B j)
    simp only [hz] at he
    rw [map_sum]
    refine Eq.trans ?_ he.symm
    apply Finset.sum_congr rfl
    intro u _
    rw [MultilinearMap.map_smul_univ]
    simp [term, smul_eq_mul]

/-- Multivariable Liouville theorem (Theorem 2.7), in coordinates with the sup norm. -/
theorem polynomial_of_growth {d : ℕ} {f : (σ → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : HasGrowth 0 d f) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ d ∧ ∀ z, eval z P = f z := by
  obtain ⟨M, hM, hbound⟩ := hg
  choose Q hdeg heval using fun n => diagonal_polynomial (iteratedFDeriv ℂ n f 0)
  refine ⟨∑ n ∈ Finset.range (d+1), C (n.factorial : ℂ)⁻¹ * Q n, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro n hn
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (hdeg n).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  · intro z
    let l := (ContinuousLinearMap.id ℂ ℂ).smulRight z
    have hl (t : ℂ) : l t = t • z := rfl
    have hdiff : Differentiable ℂ (f ∘ l) :=
      (hf.contDiff (n := 1) |>.differentiable one_ne_zero).comp l.differentiable
    have hb (t : ℂ) (ht : 1 ≤ ‖t‖) :
        ‖(f ∘ l) t‖ ≤ (M * (1 + ‖z‖) ^ d) * ‖t‖ ^ d := by
      refine (hbound _).trans ?_
      rw [dist_zero_left, hl, norm_smul, mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ hM
      apply pow_le_pow_left₀ (by positivity)
      rw [add_mul, one_mul, mul_comm ‖z‖]
      exact add_le_add_left ht _
    have H := Complex.taylorSeries_eq_of_entire' 0 1 hdiff
    rw [tsum_eq_sum (s := Finset.range (d+1))] at H
    · rw [Function.comp_apply, hl, one_smul] at H
      rw [map_sum]
      refine Eq.trans ?_ H
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, eval_C, heval, iteratedDeriv_eq_iteratedFDeriv,
        l.iteratedFDeriv_comp_right (hf.contDiff (n := n)) _ (le_refl _)]
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hl]
    · intro n hn
      have hdn : d < n := by simpa [Finset.mem_range] using hn
      simp [high_derivative_zero hdiff hdn hb]


private theorem interpolation_line {d : ℕ} {g : ℂ → ℂ} {M : ℝ}
    (h : Differentiable ℂ g) (hb : ∀ t : ℂ, 1 ≤ ‖t‖ → ‖g t‖ ≤ M * ‖t‖ ^ d) (z : ℂ) :
    g z = ∑ i ∈ Finset.range (d+1),
      g (i : ℂ) * Polynomial.eval z
        (Lagrange.basis (Finset.range (d+1)) (fun k : ℕ => (k : ℂ)) i) := by
  let P : Polynomial ℂ := ∑ i ∈ Finset.range (d+1),
    Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * Polynomial.X ^ i
  have hd : P.natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have he (w : ℂ) : P.eval w = g w := by
    have he := Complex.taylorSeries_eq_of_entire' 0 w h
    rw [tsum_eq_sum (s := Finset.range (d+1))] at he
    · simpa [P, Polynomial.eval_finsetSum] using he
    · intro n hn
      have hdn : d < n := by simpa [Finset.mem_range] using hn
      simp [high_derivative_zero h hdn hb]
  have hh : P.degree < ↑(Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have hi : Set.InjOn (fun k : ℕ => (k : ℂ)) (Finset.range (d+1) : Set ℕ) :=
    Nat.cast_injective.injOn
  have he' := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hi hh)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, he] using he'

/-- For functions of polynomial growth, joint analyticity follows from
complex differentiability by interpolating each coordinate separately. -/
theorem analytic_of_differentiable_growth {d : ℕ} {f : (σ → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : HasGrowth 0 d f) :
    AnalyticOnNhd ℂ f Set.univ := by
  classical
  obtain ⟨M,hM,hb⟩ := hg
  have hline (x v : σ → ℂ) (z : ℂ) :
      f (x + z • v) = ∑ i ∈ Finset.range (d+1), f (x + (i : ℂ) • v) *
        Polynomial.eval z (Lagrange.basis (Finset.range (d+1)) (fun k : ℕ => (k : ℂ)) i) := by
    let g := fun w : ℂ => f (x + w • v)
    have hg : Differentiable ℂ g := hf.comp
      ((differentiable_const x).add ((ContinuousLinearMap.id ℂ ℂ).smulRight v).differentiable)
    apply interpolation_line (M := M * (1 + ‖x‖ + ‖v‖) ^ d) hg
    intro t ht
    refine (hb _).trans ?_
    rw [dist_zero_left, mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hM
    apply pow_le_pow_left₀ (by positivity)
    have hu := norm_add_le x (t • v)
    rw [norm_smul] at hu
    nlinarith [norm_nonneg x]
  let B := Pi.basisFun ℂ σ
  have aux (s : Finset σ) (x : σ → ℂ) :
      AnalyticOnNhd ℂ (fun z : σ → ℂ => f (x + ∑ i ∈ s, z i • B i)) Set.univ := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp only [Finset.sum_empty, add_zero]; exact fun _ _ => analyticAt_const
    | @insert i s hi ih =>
      have eq (z : σ → ℂ) :
          f (x + ∑ j ∈ insert i s, z j • B j) =
          ∑ k ∈ Finset.range (d+1), f (x + (k : ℂ) • B i + ∑ j ∈ s, z j • B j) *
            Polynomial.eval (z i) (Lagrange.basis (Finset.range (d+1)) (fun j : ℕ => (j : ℂ)) k) := by
        rw [Finset.sum_insert hi, add_comm (z i • B i), ← add_assoc, hline]
        apply Finset.sum_congr rfl
        intro k _
        rw [add_right_comm]
      simp_rw [eq]
      apply Finset.analyticOnNhd_fun_sum
      intro k _ z hz
      refine (ih (x + (k : ℂ) • B i) z hz).mul ?_
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i).analyticAt z).aeval_polynomial _
  have hz (z : σ → ℂ) : (∑ j, z j • B j) = z := by simpa [B] using B.sum_repr z
  simpa only [hz, zero_add] using aux Finset.univ 0

/-- Theorem 2.7 for the full differentiable function algebra. -/
theorem polynomial_of_differentiable_growth {d : ℕ} {f : (σ → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : HasGrowth 0 d f) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ d ∧ ∀ z, eval z P = f z :=
  polynomial_of_growth (analytic_of_differentiable_growth hf hg) hg

end KahlerRigidity
