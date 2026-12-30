import KahlerRigidity.FiniteFibersCombination

/-!
# Principal complex minors and the size of the cofactor rows

The squared norm of a cofactor vector is the product of the full
complex volume and the complementary complex volume. This identity
uses only alternating products, so it extends over every rank drop.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ComplexConjugate
open Equiv


open scoped Matrix

private theorem signed_diagonal (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ∑ σ : Perm (Fin n), signedProduct A i σ * (Pi.single i (1:ℂ) : Fin n → ℂ) (σ i) =
      A.adjugate i i := by
  rw [signedProduct_sum,← Matrix.det_transpose,← Matrix.updateRow_transpose,
    ← Matrix.adjugate_apply,← Matrix.adjugate_transpose,Matrix.transpose_apply]

private theorem signed_inner (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (ζ : ℂ) (r : ℝ) :
    (∑ σ : Perm (Fin n), conj (ζ * signedProduct A i σ) * (r • (Pi.single i ζ : Fin n → ℂ)) (σ i)).re =
      ‖ζ‖ ^ 2 * r * (A.adjugate i i).re := by
  have he : (∑ σ : Perm (Fin n), conj (ζ * signedProduct A i σ) * (r • (Pi.single i ζ : Fin n → ℂ)) (σ i)) =
      ζ * conj ζ * r * conj (A.adjugate i i) := by
    rw [← signed_diagonal,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ i = i
    · simp only [Pi.smul_apply,h,Pi.single_eq_same,Complex.real_smul,map_mul,mul_one]
      ring
    · simp [Pi.single_eq_of_ne h]
  rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]

theorem cofactor_norm (hf : HolomorphicTuple K F) (x : X) (i : Fin n) (ζ : ℂ) :
    g.inner x (cofactor D F i ζ x) (cofactor D F i ζ x) =
      ‖ζ‖ ^ 2 * complexVolume D F x * ((rowGram D F x).adjugate i i).re := by
  change g.inner x (cofactor D F i ζ x) (frameCombination D F x
    (fun σ : Perm (Fin n) => σ i) (fun σ => ζ * signedProduct (rowGram D F x) i σ)) = _
  rw [inner_combination K hf,column_cofactor K hf,signed_inner]

def omitComponent (F : X → Fin (n+1) → ℂ) (i : Fin (n+1)) : X → Fin n → ℂ :=
  fun x j => F x (i.succAbove j)

theorem omit_holomorphic {H : X → Fin (n+1) → ℂ} (hf : HolomorphicTuple K H) (i : Fin (n+1)) :
    HolomorphicTuple K (omitComponent H i) := fun j => hf (i.succAbove j)

theorem principal_minor (H : X → Fin (n+1) → ℂ) (x : X) (i : Fin (n+1)) :
    (rowGram D H x).adjugate i i = (rowGram D (omitComponent H i) x).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,← two_mul,pow_mul,neg_sq,one_pow,
    one_pow,one_mul]
  rfl

theorem cofactor_norm_minor {H : X → Fin (n+1) → ℂ} (hf : HolomorphicTuple K H)
    (x : X) (i : Fin (n+1)) (ζ : ℂ) :
    g.inner x (cofactor D H i ζ x) (cofactor D H i ζ x) =
      ‖ζ‖ ^ 2 * complexVolume D H x * complexVolume D (omitComponent H i) x := by
  rw [cofactor_norm K hf,principal_minor]
  rfl

theorem complexVolume_continuous (hf : HolomorphicTuple K F) :
    Continuous (complexVolume D F) := by
  have h : Continuous (rowGram D F) := by
    refine continuous_matrix fun i j => ?_
    have he := rowGram_smooth K hf i j
    have hc := (Complex.continuous_ofReal.comp he.1.continuous).add
      ((Complex.continuous_ofReal.comp he.2.continuous).mul (continuous_const (y := Complex.I)))
    change Continuous (fun x => ((rowGram D F x i j).re : ℂ) +
      (rowGram D F x i j).im * Complex.I) at hc
    simpa only [Complex.re_add_im] using hc
  exact Complex.continuous_re.comp h.matrix_det

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
