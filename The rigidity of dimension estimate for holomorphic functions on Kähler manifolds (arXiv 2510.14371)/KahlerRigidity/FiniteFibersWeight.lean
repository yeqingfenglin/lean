import KahlerRigidity.FiniteFibersShear
import KahlerRigidity.FiniteFibersProjective

/-!
# The product of the Fubini–Study area factors

The projective volume density of a tuple is the complex volume
times a product of scalar area factors. Omitting one coordinate
leaves a weight constant along both cofactor vector fields.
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


def targetHeight (z : Fin n → ℂ) : ℝ := ∏ i, (1 + ‖z i‖ ^ 2)

def targetWeight (z : Fin n → ℂ) : ℝ := (targetHeight z ^ 2)⁻¹

def weightedVolume (D : LeviCivitaData g) (F : X → Fin n → ℂ) (x : X) : ℝ :=
  targetWeight (F x) * complexVolume D F x

theorem targetHeight_pos (z : E) : 0 < targetHeight z :=
  Finset.prod_pos fun i _ => by positivity

theorem targetHeight_smooth : ContDiff ℝ ∞ (targetHeight (n := n)) := by
  classical
  have h (i : Fin n) : ContDiff ℝ ∞ (fun z : E => 1 + ‖z i‖ ^ 2) :=
    contDiff_const.add ((contDiff_apply ℝ ℂ i).norm_sq ℂ)
  unfold targetHeight
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i S hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem targetWeight_smooth : ContDiff ℝ ∞ (targetWeight (n := n)) :=
  (targetHeight_smooth.pow 2).inv (fun z => (sq_pos_of_pos (targetHeight_pos z)).ne')

theorem targetWeight_nonneg (z : E) : 0 ≤ targetWeight z := by
  unfold targetWeight
  positivity

theorem weightedVolume_nonneg (hf : HolomorphicTuple K F) (x : X) :
    0 ≤ weightedVolume D F x :=
  mul_nonneg (targetWeight_nonneg _) (rowGram_det K hf x).1

theorem weightedVolume_continuous (hf : HolomorphicTuple K F) :
    Continuous (weightedVolume D F) := by
  have hF : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hf j).1
  exact (targetWeight_smooth.continuous.comp hF.continuous).mul (complexVolume_continuous K hf)

variable {H : X → Fin (n+1) → ℂ}

theorem weightedVolume_split (D : LeviCivitaData g) (H : X → Fin (n+1) → ℂ)
    (i : Fin (n+1)) (x : X) :
    weightedVolume D H x =
      targetWeight (omitComponent H i x) * (complexVolume D H x / projectiveDenom H i x ^ 2) := by
  rw [weightedVolume,targetWeight,targetHeight,Fin.prod_univ_succAbove _ i,mul_pow,
    mul_inv_rev,projectiveDenom_eq]
  unfold targetWeight targetHeight omitComponent
  ring

theorem omit_weight (hf : HolomorphicTuple K H) (i : Fin (n+1)) :
    ContMDiff Iᵣ R ∞ (targetWeight ∘ omitComponent H i) ∧
      ∀ x ζ, mvfderiv Iᵣ (targetWeight ∘ omitComponent H i) x (cofactor D H i ζ x) = 0 := by
  have hh := omit_holomorphic K hf i
  have h : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ (omitComponent H i) :=
    contMDiff_pi_space.mpr fun j => (hh j).1
  refine ⟨targetWeight_smooth.contMDiff.comp h,fun x ζ => ?_⟩
  have he : mvfderiv Iᵣ (omitComponent H i) x (cofactor D H i ζ x) = 0 := by
    rw [← column_eq K hh]
    funext j
    change column H x (cofactor D H i ζ x) (i.succAbove j) = 0
    rw [column_cofactor K hf,Pi.smul_apply,Pi.single_eq_of_ne (Fin.succAbove_ne i j),smul_zero]
  change mfderiv Iᵣ 𝓘(ℝ,E) (omitComponent H i) x (cofactor D H i ζ x) = 0 at he
  rw [mvfderiv_comp x ((targetWeight_smooth.differentiable (by simp) _).mdifferentiableAt)
    ((h x).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,he,map_zero]

theorem cofactor_rotate (hf : HolomorphicTuple K F) (x : X) (i : Fin n) :
    K.J x (cofactor D F i 1 x) = cofactor D F i Complex.I x := by
  have he (j : Fin n) : frame D F (Sum.inr j) x = K.J x (frame D F (Sum.inl j) x) :=
    (congrFun (frame_rotate K hf _) x).symm
  simp only [cofactor,map_sum,map_add,map_smul,one_mul,he,K.sq,smul_neg,
    Complex.I_mul_re,Complex.I_mul_im,neg_smul,add_comm]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
