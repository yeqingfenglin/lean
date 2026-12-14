import LiuUniformization.Semisimple
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# From an infinitesimal action to diagonal automorphisms

Let a derivation act on the algebra of functions on a space. In coordinates
consisting of generalized eigenvectors, every polynomial relation splits
into relations of pure weight. If the image is algebraic, exponentiating
the weights therefore preserves the image for every complex time. This
argument does not require integration of a vector field on the source.
-/

noncomputable section
set_option autoImplicit false

namespace LiuUniformization

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℂ R] (T : Derivation ℂ R R)

private theorem weight_of_difference {u : R} {a : ℂ}
    (h : (T.toLinearMap - a • (1 : Module.End ℂ R)) u ∈ Module.End.maxGenEigenspace T.toLinearMap a) :
    u ∈ Module.End.maxGenEigenspace T.toLinearMap a := by
  rw [Module.End.mem_maxGenEigenspace] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, by rw [pow_succ, Module.End.mul_apply, hk]⟩

/-- The Leibniz rule adds generalized weights, even for an algebra of
infinite vector-space dimension. -/
theorem derivation_weight_mul {u v : R} {a b : ℂ}
    (hu : u ∈ Module.End.maxGenEigenspace T.toLinearMap a)
    (hv : v ∈ Module.End.maxGenEigenspace T.toLinearMap b) :
    u * v ∈ Module.End.maxGenEigenspace T.toLinearMap (a+b) := by
  rw [Module.End.mem_maxGenEigenspace] at hu hv
  obtain ⟨m, hm⟩ := hu
  obtain ⟨k, hk⟩ := hv
  induction m generalizing u v k with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hm
    rw [hm, zero_mul]
    exact Submodule.zero_mem _
  | succ m ihm =>
    induction k generalizing v with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hk
      rw [hk, mul_zero]
      exact Submodule.zero_mem _
    | succ k ihk =>
      have h₁ := ihm (v := v) (k := k+1) (u := (T.toLinearMap - a • (1 : Module.End ℂ R)) u)
        (by rwa [← Module.End.mul_apply, ← pow_succ]) hk
      have h₂ := ihk (v := (T.toLinearMap - b • (1 : Module.End ℂ R)) v)
        (by rwa [← Module.End.mul_apply, ← pow_succ])
      apply weight_of_difference
      have h : (T.toLinearMap - (a+b) • (1 : Module.End ℂ R)) (u*v) =
          (T.toLinearMap - a • (1 : Module.End ℂ R)) u * v +
          u * (T.toLinearMap - b • (1 : Module.End ℂ R)) v := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
        simp only [Algebra.smul_def, map_add]
        ring
      rw [h]
      exact Submodule.add_mem _ h₁ h₂

private theorem weight_one : (1 : R) ∈ Module.End.maxGenEigenspace T.toLinearMap 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simp⟩

private theorem weight_pow {u : R} {a : ℂ} (hu : u ∈ Module.End.maxGenEigenspace T.toLinearMap a)
    (m : ℕ) : u ^ m ∈ Module.End.maxGenEigenspace T.toLinearMap (m • a) := by
  induction m with
  | zero => simpa only [pow_zero, zero_smul] using weight_one T
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact derivation_weight_mul T ih hu

private theorem weight_prod {ι : Type*} {F : ι → R} {w : ι → ℂ}
    (hw : ∀ i, F i ∈ Module.End.maxGenEigenspace T.toLinearMap (w i))
    (s : Finset ι) (d : ι → ℕ) :
    (∏ i ∈ s, F i ^ d i) ∈ Module.End.maxGenEigenspace T.toLinearMap (∑ i ∈ s, d i • w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using weight_one T
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact derivation_weight_mul T (weight_pow T (hw i) _) ih

/-- Any linear relation between generalized eigenvectors is preserved
when every weight space is scaled by an arbitrary scalar. -/
theorem scale_weight_relation {ι : Type*} {s : Finset ι} {F : ι → R} {w : ι → ℂ}
    (hw : ∀ i, F i ∈ Module.End.maxGenEigenspace T.toLinearMap (w i))
    (hz : ∑ i ∈ s, F i = 0) (c : ℂ → ℂ) :
    ∑ i ∈ s, c (w i) • F i = 0 := by
  classical
  let G := fun b : ℂ => ∑ i ∈ s with w i = b, F i
  have hm : ∀ i ∈ s, w i ∈ s.image w := fun _ hi => Finset.mem_image_of_mem w hi
  have hg : ∀ b ∈ s.image w, G b ∈ Module.End.maxGenEigenspace T.toLinearMap b := by
    intro b _
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
    exact hw i
  have hgz : ∑ b ∈ s.image w, G b = 0 := (Finset.sum_fiberwise_of_maps_to hm F).trans hz
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (Module.End.independent_maxGenEigenspace T.toLinearMap) (s.image w) G hg hgz
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun b hb => ?_
  calc
    _ = c b • G b := by
      unfold G
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [h b hb, smul_zero]

end Algebra

variable {N : ℕ} {X : Type*} {A : Subalgebra ℂ (X → ℂ)}
  (T : Derivation ℂ A A) {F : Fin N → A} {w : Fin N → ℂ}

private def pointEval (A : Subalgebra ℂ (X → ℂ)) (x : X) : A →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : X => ℂ) x).comp A.val

/-- The semisimple action preserves the affine image for every complex time. -/
theorem derivation_exp_mem (hw : ∀ i, F i ∈ Module.End.maxGenEigenspace T.toLinearMap (w i))
    (hS : AlgebraicSet (Set.range (fun x i => (F i).val x))) (x : X) (t : ℂ) :
    (fun i => Complex.exp (t * w i) * (F i).val x) ∈ Set.range (fun x i => (F i).val x) := by
  apply hS
  intro q hq
  let m := fun d : Fin N →₀ ℕ => q.coeff d • ∏ i, F i ^ d i
  let b := fun d : Fin N →₀ ℕ => ∑ i, d i • w i
  have hm (d : Fin N →₀ ℕ) : m d ∈ Module.End.maxGenEigenspace T.toLinearMap (b d) :=
    Submodule.smul_mem _ _ (weight_prod T hw Finset.univ d)
  have hz : ∑ d ∈ q.support, m d = 0 := by
    apply Subtype.ext
    funext y
    change pointEval A y (∑ d ∈ q.support, m d) = 0
    simp only [map_sum, m, map_smul, smul_eq_mul, map_prod, map_pow]
    have he := hq _ ⟨y,rfl⟩
    rw [MvPolynomial.eval_eq'] at he
    exact he
  have hs := scale_weight_relation T hm hz (fun a => Complex.exp (t * a))
  have he := congrArg (pointEval A x) hs
  simp only [map_sum, m, map_smul, smul_eq_mul, map_prod, map_pow, map_zero] at he
  rw [MvPolynomial.eval_eq', ← he]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hpow (k : ℕ) (z : ℂ) : Complex.exp (t * (k • z)) = Complex.exp (t * z) ^ k := by
    rw [mul_smul_comm, Complex.exp_nsmul]
  simp only [b, Finset.mul_sum, Complex.exp_sum, hpow, mul_pow,
    Finset.prod_mul_distrib]
  rw [mul_left_comm]
  rfl

/-- In particular both the diagonal time-one map and its inverse preserve
the image. Only the infinitesimal weight condition is needed. -/
theorem derivation_invariance (hw : ∀ i, F i ∈ Module.End.maxGenEigenspace T.toLinearMap (w i))
    (hS : AlgebraicSet (Set.range (fun x i => (F i).val x))) (x : X) :
    (fun i => Complex.exp (w i) * (F i).val x) ∈ Set.range (fun x i => (F i).val x) ∧
    (fun i => (Complex.exp (w i))⁻¹ * (F i).val x) ∈ Set.range (fun x i => (F i).val x) := by
  constructor
  · simpa only [one_mul] using derivation_exp_mem T hw hS x 1
  · simpa only [neg_one_mul, Complex.exp_neg] using derivation_exp_mem T hw hS x (-1)

end LiuUniformization
