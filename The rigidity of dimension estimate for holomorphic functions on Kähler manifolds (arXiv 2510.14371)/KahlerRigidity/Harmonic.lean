import KahlerRigidity.Dimension
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# The algebraic dimension bound of §4.2

The real coordinates are any nonempty subset of the variables. We distinguish
one of them by the index `none`. The coefficients are complex throughout.

Instead of estimating the dimension of the intersection with the conjugate
space, we restrict directly to a real coordinate hyperplane. For a harmonic
polynomial with harmonic square the complex bilinear gradient square vanishes.
If the polynomial has a factor t^m, divide the gradient square by t^(2m-2)
and set t = 0. Only the normal derivative survives. This raises the multiplicity
by one, and proves injectivity on the entire limiting space.
-/

noncomputable section

namespace KahlerRigidity

open MvPolynomial

variable {σ : Type*}

/-- The formal Laplacian in the real variables `s` only. -/
def lap (s : Finset σ) (f : MvPolynomial σ ℂ) :=
  ∑ i ∈ s, pderiv i (pderiv i f)

theorem lap_square (s : Finset σ) (f : MvPolynomial σ ℂ) :
    lap s (f ^ 2) = 2 * (∑ i ∈ s, (pderiv i f) ^ 2) + 2 * f * lap s f := by
  unfold lap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, pderiv_mul, map_add, pderiv_mul, pderiv_mul]
  ring

theorem isotropic_gradient {s : Finset σ} {f : MvPolynomial σ ℂ}
    (hf : lap s f = 0) (hf₂ : lap s (f ^ 2) = 0) :
    ∑ i ∈ s, (pderiv i f) ^ 2 = 0 := by
  rw [lap_square, hf, mul_zero, add_zero] at hf₂
  exact (mul_eq_zero.mp hf₂).resolve_left two_ne_zero

/-- Restriction to the hyperplane where the distinguished real variable vanishes. -/
def hyperplane (σ : Type*) : MvPolynomial (Option σ) ℂ →+* MvPolynomial σ ℂ :=
  Polynomial.constantCoeff.comp (optionEquivLeft ℂ σ).toRingEquiv.toRingHom

@[simp] lemma hyperplane_X : hyperplane σ (X none) = 0 := by
  simp [hyperplane]

lemma hyperplane_dvd {f : MvPolynomial (Option σ) ℂ} (h : hyperplane σ f = 0) :
    X none ∣ f := by
  have h' : Polynomial.X ∣ optionEquivLeft ℂ σ f :=
    Polynomial.X_dvd_iff.mpr h
  simpa using map_dvd (optionEquivLeft ℂ σ).symm h'

lemma raise_multiplicity {s : Finset (Option σ)} (hn : none ∈ s)
    {f : MvPolynomial (Option σ) ℂ} (hg : ∑ i ∈ s, (pderiv i f) ^ 2 = 0)
    {m : ℕ} (h : X none ^ (m+1) ∣ f) : X none ^ (m+2) ∣ f := by
  obtain ⟨g, rfl⟩ := h
  let v (i : Option σ) : MvPolynomial (Option σ) ℂ :=
    ((m+1 : ℕ) : MvPolynomial (Option σ) ℂ) * pderiv i (X none) * g + X none * pderiv i g
  have hv (i : Option σ) : pderiv i (X none ^ (m+1) * g) = X none ^ m * v i := by
    rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ]
    unfold v
    ring
  have hsum : ∑ i ∈ s, (v i) ^ 2 = 0 := by
    simp_rw [hv, mul_pow] at hg
    rw [← Finset.mul_sum] at hg
    exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ (pow_ne_zero _ (X_ne_zero _)))
  have htrace := congrArg (hyperplane σ) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem none hn] at htrace
  · rw [map_pow] at htrace
    have hzero := eq_zero_of_pow_eq_zero htrace
    simp only [v, pderiv_X_self, mul_one, map_add, map_mul, map_natCast,
      hyperplane_X, zero_mul, add_zero] at hzero
    have hcoeff : ((m+1 : ℕ) : MvPolynomial σ ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    obtain ⟨u, hu⟩ := hyperplane_dvd ((mul_eq_zero.mp hzero).resolve_left hcoeff)
    exact ⟨u, by rw [hu, ← mul_assoc, ← pow_succ]⟩
  · intro i _ hi
    simp [v, pderiv_X_of_ne (Ne.symm hi)]

/-- Polynomial uniqueness from zero trace on one hyperplane. -/
theorem zero_of_harmonic_square_of_trace_zero {s : Finset (Option σ)} (hn : none ∈ s)
    {f : MvPolynomial (Option σ) ℂ} (hf : lap s f = 0) (hf₂ : lap s (f ^ 2) = 0)
    (ht : hyperplane σ f = 0) : f = 0 := by
  have hm (m : ℕ) : X none ^ (m+1) ∣ f := by
    induction m with
    | zero => simpa using hyperplane_dvd ht
    | succ k hk => exact raise_multiplicity hn (isotropic_gradient hf hf₂) hk
  by_contra hne
  have h := totalDegree_le_of_dvd_of_isDomain (hm f.totalDegree) hne
  rw [totalDegree_X_pow] at h
  exact Nat.not_succ_le_self _ h

/-- Linear trace of polynomials of degree at most `d`. -/
def hyperplaneMap {d : ℕ} (V : Submodule ℂ (MvPolynomial (Option σ) ℂ))
    (hb : ∀ f ∈ V, f.totalDegree ≤ d) : V →ₗ[ℂ] restrictTotalDegree σ ℂ d where
  toFun f := ⟨hyperplane σ f.val, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_coeff_optionEquivLeft_le ℂ σ f.val 0).trans (hb _ f.property))⟩
  map_add' _ _ := Subtype.ext (map_add (hyperplane σ) _ _)
  map_smul' c f := by
    apply Subtype.ext
    change hyperplane σ (c • f.val) = c • hyperplane σ f.val
    rw [← C_mul', map_mul, ← C_mul']
    simp [hyperplane]

/-- Unified estimate for the harmonic and mixed polynomial spaces in §4.2.
No closure under multiplication is required. -/
theorem harmonic_space_bound [Fintype σ] {s : Finset (Option σ)} (hn : none ∈ s)
    {d : ℕ} (V : Submodule ℂ (MvPolynomial (Option σ) ℂ))
    (hb : ∀ f ∈ V, f.totalDegree ≤ d) (hh : ∀ f ∈ V, lap s f = 0)
    (hs : ∀ f ∈ V, lap s (f ^ 2) = 0) :
    Module.finrank ℂ V ≤ (Fintype.card σ + d).choose d := by
  rw [← finrank_degree_le]
  apply LinearMap.finrank_le_finrank_of_injective (f := hyperplaneMap V hb)
  rw [injective_iff_map_eq_zero]
  intro f hf
  exact Subtype.ext (zero_of_harmonic_square_of_trace_zero hn
    (hh _ f.property) (hs _ f.property) (congrArg Subtype.val hf))

end KahlerRigidity

