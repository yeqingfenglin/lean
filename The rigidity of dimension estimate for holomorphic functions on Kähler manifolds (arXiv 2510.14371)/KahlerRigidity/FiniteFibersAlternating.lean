import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic

/-!
# Alternating cofactor identities

Expansion in a fixed column relates each cofactor row to the
determinant. The differentiated expansion cancels in pairs when the
directional derivatives are symmetric in the two row indices.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Finset

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signedProduct (A : Matrix ι ι ℂ) (i : ι) (σ : Perm ι) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ) * ∏ k ∈ univ.erase i, A (σ k) k

theorem signedProduct_sum (A : Matrix ι ι ℂ) (i : ι) (v : ι → ℂ) :
    ∑ σ : Perm ι, signedProduct A i σ * v (σ i) = (A.updateCol i v).det := by
  rw [Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs =>
    arg 2
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, A.updateCol i v (σ j) j) =
      ∏ j ∈ univ.erase i, A (σ j) j :=
    prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [h]
  simp only [signedProduct,Matrix.updateCol_self]
  ring

theorem signedProduct_pair (A : Matrix ι ι ℂ) (i j : ι) :
    ∑ σ : Perm ι, signedProduct A i σ * A (σ i) j = if i = j then A.det else 0 := by
  rw [signedProduct_sum A i (fun k => A k j)]
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij]
    exact Matrix.det_updateCol_eq_zero (Ne.symm hij)

def signedDerivative (A : Matrix ι ι ℂ) (D : ι → ι → ι → ℂ)
    (i : ι) (σ : Perm ι) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ) * ∑ j ∈ univ.erase i,
    (∏ k ∈ (univ.erase i).erase j, A (σ k) k) * D (σ i) (σ j) j

theorem signedDerivative_cancel (A : Matrix ι ι ℂ) (D : ι → ι → ι → ℂ)
    (hD : ∀ a b c, D a b c = D b a c) (i : ι) :
    ∑ σ : Perm ι, signedDerivative A D i σ = 0 := by
  simp only [signedDerivative,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  let f (σ : Perm ι) := ((Perm.sign σ : ℤ) : ℂ) *
    ((∏ k ∈ (univ.erase i).erase j, A (σ k) k) * D (σ i) (σ j) j)
  have hij := (mem_erase.mp hj).1.symm
  have h (σ : Perm ι) : f (σ * swap i j) = -f σ := by
    have he : (∏ k ∈ (univ.erase i).erase j, A ((σ * swap i j) k) k) =
        ∏ k ∈ (univ.erase i).erase j, A (σ k) k := by
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne (mem_erase.mp hk').1 hkj]
    unfold f
    rw [he,Perm.sign_mul,Perm.sign_swap hij,Perm.mul_apply,Perm.mul_apply,
      swap_apply_left,swap_apply_right,hD (σ j)]
    simp
  have hs : ∑ σ, f σ = - ∑ σ, f σ := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (swap i j)) f]
    simp only [Equiv.coe_mulRight,h,Finset.sum_neg_distrib]
  have hz : 2 * ∑ σ, f σ = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hs
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
