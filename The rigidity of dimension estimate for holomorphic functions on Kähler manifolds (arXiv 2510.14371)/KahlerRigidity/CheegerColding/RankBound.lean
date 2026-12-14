import KahlerRigidity.CheegerColding.Restriction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# A rank bound for complex harmonic families on real Euclidean space

The columns of the Jacobian span a vector space over the rational function
field. Pairwise orthogonality of its rows for the complex bilinear form
bounds its rank by half the real dimension. A single affine coordinate
plane of that rank detects the whole family. This avoids a choice of
partial complex structure in the proof of the second dimension threshold.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MvPolynomial
open scoped Matrix

universe u
variable {σ : Type u} {ι τ : Type*} [Fintype σ] [Fintype ι]

/-- Independent columns over the fraction field, with common polynomial relations. -/
theorem column_relations {R : Type*} [CommRing R] [IsDomain R]
    (J : Matrix ι σ R) (ho : J * Jᵀ = 0) :
    ∃ (τ : Type u) (_ : Fintype τ) (e : τ → σ), Function.Injective e ∧
      LinearIndependent (FractionRing R)
        ((J.map (algebraMap R (FractionRing R))).col ∘ e) ∧
      2 * Fintype.card τ ≤ Fintype.card σ ∧ ∃ D : R, D ≠ 0 ∧
      ∀ i, ∃ c : τ → R, ∀ l, D * J l i = ∑ j, c j * J l (e j) := by
  classical
  let K := FractionRing R
  let u := algebraMap R K
  let B : Matrix ι σ K := J.map u
  have hB : B * Bᵀ = 0 := by
    ext i j
    have h := congrArg u (congrFun (congrFun ho i) j)
    simpa [B, Matrix.mul_apply, map_sum] using h
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hB
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols] at hr
  obtain ⟨τ,e,he,hsp,hli⟩ := exists_linearIndependent' K B.col
  let _ : Fintype τ := Fintype.ofInjective e he
  rw [← hsp,finrank_span_eq_card hli] at hr
  refine ⟨τ,inferInstance,e,he,hli,by omega,?_⟩
  have hex (i : σ) : ∃ c : τ → K, ∑ j, c j • B.col (e j) = B.col i := by
    apply (Submodule.mem_span_range_iff_exists_fun K (v := B.col ∘ e)).mp
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using hex
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun z : σ × τ => c z.1 z.2)
  choose b hb using hD
  refine ⟨D.val, nonZeroDivisors.ne_zero D.property, fun i => ⟨fun j => b (i,j),fun l => ?_⟩⟩
  apply IsFractionRing.injective R K
  rw [map_mul, map_sum]
  have h (j : τ) : u (b (i,j)) = u D.val * c i j := by
    simpa only [u, Algebra.smul_def] using hb (i,j)
  change u D.val * B.col i l = ∑ j, u (b (i,j) * J l (e j))
  rw [← hc i, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul,h,mul_assoc]
    rfl

omit [Fintype σ] [Fintype ι] in
theorem slice_independent [Fintype τ] {P : ι → MvPolynomial σ ℂ}
    (hi : LinearIndependent ℂ P) {e : τ → σ} (he : Function.Injective e)
    {D : MvPolynomial σ ℂ} {a : σ → ℂ} (ha : eval a D ≠ 0)
    (rel : ∀ i, ∃ c : τ → MvPolynomial σ ℂ,
      ∀ l, D * pderiv i (P l) = ∑ j, c j * pderiv (e j) (P l)) :
    LinearIndependent ℂ (fun i => slice e a (P i)) := by
  apply linearIndependent_iff'.mpr
  intro s f h l hl
  apply linearIndependent_iff'.mp hi s f _ l hl
  apply eq_zero_of_slice he ha
  · intro i
    obtain ⟨c,hc⟩ := rel i
    refine ⟨c,?_⟩
    simp only [map_sum,Derivation.map_smul,Finset.mul_sum,mul_smul_comm,hc,Finset.smul_sum]
    rw [Finset.sum_comm]
  · simpa only [map_sum,map_smul] using h

/-- The independent columns used to detect the family by restriction.
Their number controls the dimension bound before rounding to half the
ambient dimension. -/
theorem isotropic_columns {d : ℕ} {P : ι → MvPolynomial σ ℂ}
    (hi : LinearIndependent ℂ P) (hd : ∀ l, (P l).totalDegree ≤ d)
    (ho : ∀ l m, ∑ i, pderiv i (P l) * pderiv i (P m) = 0) :
    let R := MvPolynomial σ ℂ
    let J : Matrix ι σ R := Matrix.of fun l i => pderiv i (P l)
    ∃ (τ : Type u) (_ : Fintype τ) (e : τ → σ),
      LinearIndependent (FractionRing R)
        ((J.map (algebraMap R (FractionRing R))).col ∘ e) ∧
      2 * Fintype.card τ ≤ Fintype.card σ ∧
      Fintype.card ι ≤ (Fintype.card τ + d).choose d := by
  let J : Matrix ι σ (MvPolynomial σ ℂ) := Matrix.of fun l i => pderiv i (P l)
  have hJ : J * Jᵀ = 0 := by
    apply Matrix.ext
    intro l m
    exact ho l m
  obtain ⟨τ,t,e,he,hli,hr,D,hD,rel⟩ := column_relations J hJ
  have hex : ∃ a : σ → ℂ, eval a D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun a => by rw [h,map_zero])
  obtain ⟨a,ha⟩ := hex
  have hs := slice_independent hi he ha rel
  let V := restrictTotalDegree τ ℂ d
  let Q (l : ι) : V := ⟨slice e a (P l), (mem_restrictTotalDegree ..).mpr
    ((slice_degree he a _).trans (hd l))⟩
  have hQ : LinearIndependent ℂ Q :=
    LinearIndependent.of_comp V.subtype (show LinearIndependent ℂ (V.subtype ∘ Q) from hs)
  refine ⟨τ,t,e,hli,hr,?_⟩
  have hcard := hQ.fintype_card_le_finrank
  rw [show Module.finrank ℂ V = _ from finrank_degree_le τ d] at hcard
  exact hcard

/-- The sharp upper bound in k real variables. Pairwise gradient orthogonality
is automatic if each member of the span and its square are harmonic. -/
theorem isotropic_family_bound {d : ℕ} {P : ι → MvPolynomial σ ℂ}
    (hi : LinearIndependent ℂ P) (hd : ∀ l, (P l).totalDegree ≤ d)
    (ho : ∀ l m, ∑ i, pderiv i (P l) * pderiv i (P m) = 0) :
    Fintype.card ι ≤ (Fintype.card σ / 2 + d).choose d := by
  obtain ⟨τ,t,_,_,hr,hcard⟩ := isotropic_columns hi hd ho
  exact hcard.trans (Nat.choose_le_choose d (by omega))

end KahlerRigidity.CheegerColding
