import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Counting monomials of bounded total degree, including the zero-variable case. -/

noncomputable section

namespace KahlerRigidity

open MvPolynomial

/-- Sum of all exponents of a monomial. -/
def weight {σ : Type*} (e : σ →₀ ℕ) := e.sum (fun _ i => i)

lemma weight_split {σ : Type*} (e : Option σ →₀ ℕ) :
    weight e = e none + weight e.some :=
  e.sum_option_index (fun _ i => i) (fun _ => rfl) (fun _ _ _ => rfl)

/-- The exponent of the extra variable is the unused degree. -/
def homogenizeExponents (σ : Type*) (d : ℕ) :
    {e : σ →₀ ℕ // weight e ≤ d} ≃ {e : Option σ →₀ ℕ // weight e = d} where
  toFun a := ⟨a.val.optionElim (d - weight a.val), by
    rw [weight_split, Finsupp.optionElim_apply_none, Finsupp.some_optionElim,
      Nat.sub_add_cancel a.property]⟩
  invFun a := ⟨a.val.some, by
    have h := a.property
    rw [weight_split] at h
    omega⟩
  left_inv a := Subtype.ext (Finsupp.some_optionElim _ _)
  right_inv a := by
    apply Subtype.ext
    change a.val.some.optionElim (d - weight a.val.some) = a.val
    have h := a.property
    rw [weight_split] at h
    rw [show d - weight a.val.some = a.val none by omega, Finsupp.optionElim_some]

theorem count_homogeneous (σ : Type*) [Fintype σ] (d : ℕ) :
    Nat.card {e : σ →₀ ℕ // weight e = d} = (Fintype.card σ + d - 1).choose d := by
  classical
  exact (Nat.card_congr (Sym.equivNatSum σ d).symm).trans (by
    rw [Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card])

theorem count_monomials (σ : Type*) [Fintype σ] (d : ℕ) :
    Nat.card {e : σ →₀ ℕ // weight e ≤ d} = (Fintype.card σ + d).choose d := by
  rw [Nat.card_congr (homogenizeExponents σ d), count_homogeneous, Fintype.card_option,
    show Fintype.card σ + 1 + d - 1 = Fintype.card σ + d by omega]

/-- The dimension used for the Euclidean comparison spaces in §1. -/
theorem finrank_degree_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Module.finrank ℂ (restrictTotalDegree σ ℂ d) = (Fintype.card σ + d).choose d :=
  (Module.finrank_eq_nat_card_basis
    (basisRestrictSupport ℂ {e : σ →₀ ℕ | weight e ≤ d})).trans (count_monomials σ d)

end KahlerRigidity

