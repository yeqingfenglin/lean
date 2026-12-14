import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-!
# The diagonal part of a linear action on an affine algebraic set

In Jordan coordinates a linear orbit consists of exponential-polynomial
sequences. To remove the polynomial factors, group monomials of a defining
equation by their multiplicative weights. The groups belong to independent
generalized eigenspaces of the shift. This works even with resonances.
-/

noncomputable section
set_option autoImplicit false

namespace LiuUniformization

open Polynomial

private def shift : Module.End ℂ (ℕ → ℂ) where
  toFun f k := f (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_diff (b : ℂ) (p : Polynomial ℂ) (m k : ℕ) :
    ((shift - b • (1 : Module.End ℂ (ℕ → ℂ))) ^ m)
      (fun j => b ^ j * p.eval (j : ℂ)) k =
    b ^ k * b ^ m * ((fwdDiff (1 : ℂ))^[m] p.eval) (k : ℂ) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hs (f : ℕ → ℂ) : shift f k = f (k + 1) := rfl
    rw [hs, ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one,
      pow_succ, pow_succ]
    ring

private theorem weight_mem (b : ℂ) (p : Polynomial ℂ) :
    (fun k : ℕ => b ^ k * p.eval (k : ℂ)) ∈ shift.maxGenEigenspace b := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨p.natDegree + 1, funext fun k => ?_⟩
  rw [shift_diff, p.fwdDiff_iter_degree_add_one_eq_zero, Pi.zero_apply, mul_zero,
    Pi.zero_apply]

/-- In an identically zero exponential-polynomial sum with distinct bases,
the constant term of each polynomial coefficient vanishes. -/
theorem constant_terms_zero (s : Finset ℂ) (q : ℂ → Polynomial ℂ)
    (hz : ∀ k : ℕ, ∑ b ∈ s, b ^ k * (q b).eval (k : ℂ) = 0) :
    ∀ b ∈ s, (q b).eval 0 = 0 := by
  let v : ℂ → ℕ → ℂ := fun b k => b ^ k * (q b).eval (k : ℂ)
  have hv : ∑ b ∈ s, v b = 0 := by
    funext k
    rw [Finset.sum_apply]
    exact hz k
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    shift.independent_maxGenEigenspace s v (fun b _ => weight_mem b (q b)) hv
  intro b hb
  simpa [v] using congrFun (h b hb) 0

variable {N : ℕ}

/-- Membership is determined by the vanishing ideal. -/
def AlgebraicSet (S : Set (Fin N → ℂ)) : Prop :=
  ∀ x, (∀ q : MvPolynomial (Fin N) ℂ, (∀ y ∈ S, MvPolynomial.eval y q = 0) →
    MvPolynomial.eval x q = 0) → x ∈ S

private theorem orbit_expansion (q : MvPolynomial (Fin N) ℂ)
    (a : Fin N → ℂ) (p : Fin N → Polynomial ℂ) :
    ∃ (s : Finset ℂ) (Q : ℂ → Polynomial ℂ), ∀ (φ : ℂ →* ℂ) (t : ℂ),
      MvPolynomial.eval (fun i => φ (a i) * (p i).eval t) q =
        ∑ b ∈ s, φ b * (Q b).eval t := by
  classical
  let w := fun d : Fin N →₀ ℕ => ∏ i, a i ^ d i
  let P := fun d : Fin N →₀ ℕ => C (q.coeff d) * ∏ i, p i ^ d i
  let s := q.support.image w
  let Q := fun b : ℂ => ∑ d ∈ q.support with w d = b, P d
  refine ⟨s, Q, fun φ t => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hw : ∀ d ∈ q.support, w d ∈ s := fun _ hd => Finset.mem_image_of_mem w hd
  rw [← Finset.sum_fiberwise_of_maps_to hw]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Q
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← (Finset.mem_filter.mp hd).2]
  simp only [P, w, eval_mul, eval_C, eval_prod, eval_pow, map_prod, map_pow,
    mul_pow, Finset.prod_mul_distrib]
  ring

variable {S : Set (Fin N → ℂ)} {a : Fin N → ℂ}

/-- An algebraic set containing a Jordan orbit contains the point obtained
by applying any multiplicative character to its eigenvalues. -/
theorem diagonal_mem_of_orbit (hS : AlgebraicSet S) (p : Fin N → Polynomial ℂ)
    (ho : ∀ k : ℕ, (fun i => (a i)^k * (p i).eval (k:ℂ)) ∈ S) (φ : ℂ →* ℂ) :
    (fun i => φ (a i) * (p i).eval 0) ∈ S := by
  apply hS
  intro q hq
  obtain ⟨s, Q, he⟩ := orbit_expansion q a p
  have hz := constant_terms_zero s Q fun k =>
    (he (powMonoidHom k) (k : ℂ)).symm.trans (hq _ (ho k))
  rw [he]
  exact Finset.sum_eq_zero fun b hb => by rw [hz b hb, mul_zero]

/-- Both the diagonal action and its inverse preserve an algebraic set
containing all forward Jordan orbits. The second action is an inverse
when every eigenvalue is nonzero. -/
theorem semisimple_invariance (hS : AlgebraicSet S)
    (horbit : ∀ x ∈ S, ∃ p : Fin N → Polynomial ℂ,
      (∀ i, (p i).eval 0 = x i) ∧ ∀ k : ℕ, (fun i => (a i)^k * (p i).eval (k:ℂ)) ∈ S)
    (x : Fin N → ℂ) (hx : x ∈ S) :
    (fun i => a i * x i) ∈ S ∧ (fun i => (a i)⁻¹ * x i) ∈ S := by
  obtain ⟨p,hp,ho⟩ := horbit x hx
  have h (φ : ℂ →* ℂ) : (fun i => φ (a i) * x i) ∈ S := by
    simpa only [hp] using diagonal_mem_of_orbit hS p ho φ
  exact ⟨h (MonoidHom.id _), h invMonoidHom⟩

end LiuUniformization
