import KahlerRigidity.RealLaplacian

/-! # Conjugation and independence of the real variables, Lemmas 4.4 and 4.5 -/

noncomputable section
namespace KahlerRigidity
open MvPolynomial
open scoped ComplexConjugate

variable {σ : Type*} {s : Finset σ} {P Q : MvPolynomial σ ℂ}

/-- The involution T in §4 conjugates coefficients, leaving the variables fixed. -/
def conjugateCoeffs (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) P

theorem eval_conjugateCoeffs (P : MvPolynomial σ ℂ) (z : σ → ℂ)
    (hz : ∀ i, (z i).im = 0) : eval z (conjugateCoeffs P) = conj (eval z P) := by
  have h : (starRingEnd ℂ) ∘ z = z := funext fun i => Complex.conj_eq_iff_im.mpr (hz i)
  unfold conjugateCoeffs
  rw [eval_map, eval₂_comp, h]

/-- Polarization of the gradient identity. -/
theorem gradient_orthogonal {V : Submodule ℂ (MvPolynomial σ ℂ)}
    (h : ∀ f ∈ V, lap s f = 0) (hsq : ∀ f ∈ V, lap s (f^2) = 0)
    (hP : P ∈ V) (hQ : Q ∈ V) : ∑ i ∈ s, pderiv i P * pderiv i Q = 0 := by
  have hg (f) (hf : f ∈ V) := isotropic_gradient (h f hf) (hsq f hf)
  have hh := hg _ (V.add_mem hP hQ)
  have he : (∑ i ∈ s, (pderiv i (P + Q)) ^ 2) =
      (∑ i ∈ s, (pderiv i P) ^ 2) + (∑ i ∈ s, (pderiv i Q) ^ 2) +
      2 * ∑ i ∈ s, pderiv i P * pderiv i Q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add]
    ring
  rw [he, hg P hP, hg Q hQ, zero_add, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

theorem pderiv_zero_of_conjugate_gradient
    (h : ∑ i ∈ s, pderiv i P * pderiv i (conjugateCoeffs P) = 0)
    (i : σ) (hi : i ∈ s) : pderiv i P = 0 := by
  apply eq_of_eval_real
  intro z hz
  rw [map_zero]
  have hh := congrArg (eval z) h
  rw [map_sum, map_zero] at hh
  have he (j : σ) : eval z (pderiv j P * pderiv j (conjugateCoeffs P)) =
      (Complex.normSq (eval z (pderiv j P)) : ℂ) := by
    rw [map_mul, conjugateCoeffs, pderiv_map, ← conjugateCoeffs, eval_conjugateCoeffs _ z hz,
      Complex.mul_conj]
  simp_rw [he] at hh
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hh
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hh i hi)

theorem notMem_vars_of_pderiv_zero {i : σ} (h : pderiv i P = 0) : i ∉ P.vars := by
  classical
  rw [mem_vars_iff_mem_support]
  rintro ⟨b,hb,hi⟩
  have hb' : Finsupp.single i 1 ≤ b := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hh := coeff_pderiv (i := i) P (b - Finsupp.single i 1)
  rw [h, coeff_zero, tsub_add_cancel_of_le hb'] at hh
  have hm : ((↑((b - Finsupp.single i 1 : σ →₀ ℕ) i) : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (mul_ne_zero (mem_support_iff.mp hb) hm) hh.symm

/-- A stronger form of Lemma 4.5. Membership of both f and Tf suffices. -/
theorem independent_real_vars {V : Submodule ℂ (MvPolynomial σ ℂ)}
    (h : ∀ f ∈ V, lap s f = 0) (hsq : ∀ f ∈ V, lap s (f^2) = 0)
    (hP : P ∈ V) (hT : conjugateCoeffs P ∈ V) : Disjoint s P.vars := by
  rw [Finset.disjoint_left]
  intro i hi
  exact notMem_vars_of_pderiv_zero
    (pderiv_zero_of_conjugate_gradient (gradient_orthogonal h hsq hP hT) i hi)

/-- Lemma 4.5 without a dimension restriction on the complex factor. -/
theorem independent_of_fixed {P : MvPolynomial σ ℂ}
    (h : lap s P = 0) (hsq : lap s (P^2) = 0)
    (hT : conjugateCoeffs P = P) : Disjoint s P.vars := by
  rw [Finset.disjoint_left]
  intro i hi
  apply notMem_vars_of_pderiv_zero
  apply pderiv_zero_of_conjugate_gradient (s := s) _ i hi
  simp_rw [hT, ← pow_two]
  exact isotropic_gradient h hsq

/-- Lemma 4.4 on a real domain. -/
theorem constant_of_conjugate_mem [Fintype σ] {V : Submodule ℂ (MvPolynomial σ ℂ)}
    (h : ∀ f ∈ V, lap Finset.univ f = 0) (hsq : ∀ f ∈ V, lap Finset.univ (f^2) = 0)
    (hP : P ∈ V) (hT : conjugateCoeffs P ∈ V) : P = C (P.coeff 0) := by
  rw [← vars_eq_empty_iff_eq_C]
  exact Finset.eq_empty_of_forall_notMem fun i =>
    Finset.disjoint_left.mp (independent_real_vars h hsq hP hT) (Finset.mem_univ i)

end KahlerRigidity
