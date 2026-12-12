import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import KahlerRigidity.Dimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Affine deck transformations and polynomial growth

Theorem 3.3 reduces to a statement about a free affine action. A linear
functional L separating the translation from the range of I − A turns
the action into translation by one in that coordinate. An invariant
polynomial that vanishes on L = 0 then vanishes on infinitely many parallel
hyperplanes. This also works for linear parts that are not unitary.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial
variable {σ : Type*} [Fintype σ]


omit [Fintype σ] in
private theorem separating_coordinate (A : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) (c : σ → ℂ)
    (h : ∀ x, A x + c ≠ x) :
    ∃ L : (σ → ℂ) →ₗ[ℂ] ℂ, L c = 1 ∧ ∀ x, L (A x + c) = L x + 1 := by
  let B := LinearMap.id - A
  have hn : c ∉ LinearMap.range B := by
    rintro ⟨x, rfl⟩
    exact h x (add_sub_cancel _ _)
  obtain ⟨f, hf, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let L := (f c)⁻¹ • f
  have he : L c = 1 := inv_mul_cancel₀ hf
  refine ⟨L, he, fun x => ?_⟩
  have h0 : f (B x) = 0 := by
    have ht : f (B x) ∈ (LinearMap.range B).map f := ⟨B x, ⟨x,rfl⟩,rfl⟩
    rwa [hfB, Submodule.mem_bot] at ht
  change f (x - A x) = 0 at h0
  rw [map_sub, sub_eq_zero] at h0
  rw [map_add, he]
  simp only [L, LinearMap.smul_apply, h0]

private def coordPolynomial (L : (σ → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial σ ℂ :=
  ∑ i, C (L (Pi.basisFun ℂ σ i)) * X i

private lemma coord_eval (L : (σ → ℂ) →ₗ[ℂ] ℂ) (x : σ → ℂ) :
    eval x (coordPolynomial L) = L x := by
  have h := congrArg L ((Pi.basisFun ℂ σ).sum_repr x)
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  unfold coordPolynomial
  simp only [map_sum, map_mul, eval_C, eval_X]
  simpa only [mul_comm] using h

private lemma coord_degree (L : (σ → ℂ) →ₗ[ℂ] ℂ) :
    (coordPolynomial L).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

omit [Fintype σ] in
/-- Invariance and a vanishing hyperplane force a polynomial to vanish identically. -/
theorem deck_polynomial_zero {τ : (σ → ℂ) → (σ → ℂ)} {c : σ → ℂ}
    {L : (σ → ℂ) →ₗ[ℂ] ℂ} (hc : L c = 1) (hτ : ∀ x, L (τ x) = L x + 1)
    {p : MvPolynomial σ ℂ} (hinv : ∀ x, eval (τ x) p = eval x p)
    (hz : ∀ x, L x = 0 → eval x p = 0) : p = 0 := by
  have hv (k : ℕ) : ∀ y, L y = -(k:ℂ) → eval y p = 0 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      intro y hy
      rw [← hinv]
      apply ih
      rw [hτ, hy, Nat.cast_succ]
      ring
  apply MvPolynomial.funext
  intro x
  let g (i : σ) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (c i)
  let q := eval₂Hom Polynomial.C g p
  have he (t : ℂ) : q.eval t = eval (x + t • c) p := by
    have hh : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C g) = eval (x + t • c) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [g]
        exact mul_comm _ _
    exact DFunLike.congr_fun hh p
  have hq : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f (k : ℕ) := -(k:ℂ) - L x
    have hfi : Function.Injective f := by
      intro i j hij
      simpa [f] using hij
    apply (Set.infinite_range_of_injective hfi).mono
    rintro _ ⟨k,rfl⟩
    rw [Set.mem_ofPred_eq, he, Polynomial.eval_zero]
    apply hv k
    rw [map_add, map_smul, hc, smul_eq_mul, mul_one]
    unfold f
    ring
  simpa [hq] using (he 0).symm

/-- The dimension bound at the core of the flat-cover step in Theorem 3.3. -/
theorem affine_deck_bound {d : ℕ} (hd : 0 < d)
    (V : Submodule ℂ (MvPolynomial σ ℂ)) (hb : ∀ f ∈ V, f.totalDegree ≤ d)
    (A : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) (c : σ → ℂ) (hfree : ∀ x, A x + c ≠ x)
    (hinv : ∀ f ∈ V, ∀ x, eval (A x + c) f = eval x f) :
    Module.finrank ℂ V + (Fintype.card σ + d - 1).choose (d-1) ≤
      (Fintype.card σ + d).choose d := by
  obtain ⟨L,hc,hτ⟩ := separating_coordinate A c hfree
  let P := coordPolynomial L
  have hP : P ≠ 0 := by
    intro he
    have hh := coord_eval L c
    rw [show coordPolynomial L = 0 from he, map_zero, hc] at hh
    exact zero_ne_one hh
  let W := restrictTotalDegree σ ℂ (d-1)
  let F : (V × W) →ₗ[ℂ] restrictTotalDegree σ ℂ d := {
    toFun := fun z => ⟨z.1.val + P * z.2.val, by
      apply (mem_restrictTotalDegree _ _ _).mpr
      refine (totalDegree_add _ _).trans (max_le (hb _ z.1.property) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 : P.totalDegree ≤ 1 := coord_degree L
      have h2 := (mem_restrictTotalDegree _ _ _).mp z.2.property
      omega⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change x.1.val + y.1.val + P * (x.2.val + y.2.val) = _ + (_ + _)
      rw [mul_add]
      ring
    map_smul' := by
      intro a x
      apply Subtype.ext
      change a • x.1.val + P * (a • x.2.val) = a • (x.1.val + P * x.2.val)
      rw [smul_add, mul_smul_comm] }
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p,q⟩ h
    have h0 : p.val + P * q.val = 0 := congrArg Subtype.val h
    have hp : p.val = 0 := by
      apply deck_polynomial_zero hc hτ (hinv _ p.property)
      intro x hx
      have ha := congrArg (eval x) h0
      simpa only [map_add, map_mul, P, coord_eval, hx, zero_mul, add_zero, map_zero] using ha
    rw [hp, zero_add] at h0
    exact Prod.ext (Subtype.ext hp) (Subtype.ext ((mul_eq_zero.mp h0).resolve_left hP))
  let : Module.Finite ℂ (V × W) := Module.Finite.of_injective F hi
  let : Module.Finite ℂ V := Module.Finite.of_injective (LinearMap.inl ℂ V W)
    LinearMap.inl_injective
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, finrank_degree_le, 
    finrank_degree_le, show Fintype.card σ + (d-1) = Fintype.card σ + d - 1 by omega] at h
  exact h

/-- A free affine action with sufficiently many invariant polynomials is trivial.
No metric preservation assumption on the linear parts is needed. -/
theorem affine_deck_trivial {G : Type*} [One G] {d : ℕ} (hd : 0 < d)
    (V : Submodule ℂ (MvPolynomial σ ℂ)) (hb : ∀ f ∈ V, f.totalDegree ≤ d)
    (hdim : (Fintype.card σ + d).choose d <
        Module.finrank ℂ V + (Fintype.card σ + d - 1).choose (d-1))
    (A : G → (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) (c : G → σ → ℂ)
    (hfix : ∀ g x, A g x + c g = x → g = 1)
    (hinv : ∀ g, ∀ f ∈ V, ∀ x, eval (A g x + c g) f = eval x f) :
    ∀ g : G, g = 1 := by
  intro g
  by_contra hn
  exact hdim.not_ge (affine_deck_bound hd V hb (A g) (c g)
    (fun x hx => hn (hfix g x hx)) (hinv g))

end KahlerRigidity
