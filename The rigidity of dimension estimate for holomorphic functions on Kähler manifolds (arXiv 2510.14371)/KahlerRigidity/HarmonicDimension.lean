import KahlerRigidity.Harmonic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lemma 2.9 with at least one real variable

For a polynomial f divisible by the square of a real coordinate, harmonicity
forces f to vanish identically. Consequently the endomorphism
g ↦ Δ(t² g) of the lower degree space is injective and hence surjective.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial

variable {σ : Type*}

private theorem derivative_weight {i : σ} {P : MvPolynomial σ ℂ} {a : σ →₀ ℕ}
    (ha : a ∈ (pderiv i P).support) : weight a + 1 ≤ P.totalDegree := by
  rw [mem_support_iff, coeff_pderiv] at ha
  have hb : a + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have h : (a + Finsupp.single i 1).degree ≤ P.totalDegree := le_totalDegree hb
  rw [map_add, Finsupp.degree_single] at h
  exact h

private theorem second_weight {i : σ} {P : MvPolynomial σ ℂ} {a : σ →₀ ℕ}
    (ha : a ∈ (pderiv i (pderiv i P)).support) : weight a + 2 ≤ P.totalDegree := by
  rw [mem_support_iff, coeff_pderiv] at ha
  have hb : a + Finsupp.single i 1 ∈ (pderiv i P).support :=
    mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have h := derivative_weight hb
  change (a + Finsupp.single i 1).degree + 1 ≤ _ at h
  rw [map_add, Finsupp.degree_single] at h
  exact h

lemma lap_zero_of_degree_lt_two (s : Finset σ) {P : MvPolynomial σ ℂ}
    (h : P.totalDegree < 2) : lap s P = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_contra hn
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have := second_weight ha
  omega

/-- Laplace operator between spaces with the exact degree loss. -/
def laplaceMap (s : Finset σ) (r : ℕ) :
    restrictTotalDegree σ ℂ (r+2) →ₗ[ℂ] restrictTotalDegree σ ℂ r where
  toFun P := ⟨lap s P.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply totalDegree_finsetSum_le
    intro i _
    rw [totalDegree, Finset.sup_le_iff]
    intro a ha
    exact Nat.le_of_add_le_add_right ((second_weight ha).trans
      ((mem_restrictTotalDegree _ _ _).mp P.property))⟩
  map_add' P Q := by
    apply Subtype.ext
    change lap s (P.val + Q.val) = lap s P.val + lap s Q.val
    simp only [lap, map_add, Finset.sum_add_distrib]
  map_smul' c P := by
    apply Subtype.ext
    change lap s (c • P.val) = c • lap s P.val
    simp only [lap, smul_eq_C_mul, pderiv_C_mul, Finset.mul_sum]

private lemma differentiate_factor {m : ℕ} {i : Option σ} {g : MvPolynomial (Option σ) ℂ} :
    pderiv i (X none ^ (m+1) * g) = X none ^ m *
      (((m+1 : ℕ) : MvPolynomial (Option σ) ℂ) * pderiv i (X none) * g + X none * pderiv i g) := by
  rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ]
  ring

private lemma raise_harmonic_order {s : Finset (Option σ)} (hn : none ∈ s)
    {f : MvPolynomial (Option σ) ℂ} (hf : lap s f = 0)
    {m : ℕ} (h : X none ^ (m+2) ∣ f) : X none ^ (m+3) ∣ f := by
  obtain ⟨g,rfl⟩ := h
  let v (i : Option σ) : MvPolynomial (Option σ) ℂ :=
    ((m+2 : ℕ) : MvPolynomial (Option σ) ℂ) * pderiv i (X none) * g + X none * pderiv i g
  let w (i : Option σ) : MvPolynomial (Option σ) ℂ :=
    ((m+1 : ℕ) : MvPolynomial (Option σ) ℂ) * pderiv i (X none) * v i + X none * pderiv i (v i)
  have hw (i : Option σ) :
      pderiv i (pderiv i (X none ^ (m+2) * g)) = X none ^ m * w i := by
    rw [differentiate_factor, differentiate_factor]
  unfold lap at hf
  simp_rw [hw] at hf
  rw [← Finset.mul_sum] at hf
  have hs := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (X_ne_zero _))
  have ht := congrArg (hyperplane σ) hs
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem none hn] at ht
  · simp only [w, v, pderiv_X_self, mul_one, map_add, map_mul, map_natCast,
      hyperplane_X, zero_mul, add_zero] at ht
    have h₁ : ((m+1 : ℕ) : MvPolynomial σ ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h₂ : ((m+2 : ℕ) : MvPolynomial σ ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    obtain ⟨u,hu⟩ := hyperplane_dvd ((mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left h₁)).resolve_left h₂)
    exact ⟨u, by rw [hu, ← mul_assoc, ← pow_succ]⟩
  · intro i _ hi
    simp [w, pderiv_X_of_ne (Ne.symm hi)]

theorem harmonic_zero_of_square_dvd {s : Finset (Option σ)} (hn : none ∈ s)
    {f : MvPolynomial (Option σ) ℂ} (hf : lap s f = 0) (ht : X none ^ 2 ∣ f) : f = 0 := by
  have hm (m : ℕ) : X none ^ (m+2) ∣ f := by
    induction m with
    | zero => exact ht
    | succ k hk => exact raise_harmonic_order hn hf hk
  by_contra hne
  have h := totalDegree_le_of_dvd_of_isDomain (hm f.totalDegree) hne
  rw [totalDegree_X_pow] at h
  omega

/-- Equation (2.2). -/
theorem laplace_surjective [Fintype σ] {s : Finset (Option σ)} (hn : none ∈ s) (r : ℕ) :
    Function.Surjective (laplaceMap s r) := by
  let L : restrictTotalDegree (Option σ) ℂ r →ₗ[ℂ] restrictTotalDegree (Option σ) ℂ (r+2) :=
    { toFun := fun P => ⟨X none ^ 2 * P.val, by
        apply (mem_restrictTotalDegree _ _ _).mpr
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X_pow, Nat.add_comm]
        exact Nat.add_le_add_right ((mem_restrictTotalDegree _ _ _).mp P.property) _⟩
      map_add' := fun P Q => Subtype.ext (mul_add _ P.val Q.val)
      map_smul' := fun c P => Subtype.ext (mul_smul_comm c _ P.val) }
  have hi : Function.Injective ((laplaceMap s r).comp L) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hp : X none ^ 2 * P.val = 0 :=
      harmonic_zero_of_square_dvd hn (congrArg Subtype.val hP) (dvd_mul_right _ _)
    exact Subtype.ext ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (X_ne_zero _)))
  intro P
  obtain ⟨Q, hQ⟩ := LinearMap.surjective_of_injective hi P
  exact ⟨L Q, hQ⟩

/-- Lemma 2.9 for degree d = r+2. For d < 2 the entire polynomial space
is harmonic by `lap_zero_of_degree_lt_two`. -/
theorem harmonic_dimension [Fintype σ] {s : Finset (Option σ)} (hn : none ∈ s) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (laplaceMap s r)) =
      (Fintype.card σ + 1 + (r+2)).choose (r+2) - (Fintype.card σ + 1 + r).choose r := by
  have h := (laplaceMap s r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (laplace_surjective hn r), finrank_top,
    finrank_degree_le, finrank_degree_le, Fintype.card_option] at h
  omega

end KahlerRigidity

