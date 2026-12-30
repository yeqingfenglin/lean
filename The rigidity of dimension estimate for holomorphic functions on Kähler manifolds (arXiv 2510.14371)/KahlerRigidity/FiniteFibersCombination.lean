import KahlerRigidity.FiniteFibersCofactor
import Mathlib.Analysis.Matrix.PosDef

/-!
# Complex Gram matrix and the cofactor frame

The real and imaginary gradients give a concrete real tangent vector
for each complex linear combination. Its squared norm is the Hermitian
quadratic form of the complex Gram matrix.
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


open scoped Matrix ComplexOrder
open private part from KahlerRigidity.UniformWeight

theorem column_re_frame (hf : HolomorphicTuple K F) (x : X) (v : TX x) (j : Fin n) :
    (column F x v j).re = g.inner x (frame D F (Sum.inl j) x) v := by
  rw [frame,D.inner_gradient]
  exact (part ((hf j).1 x) Complex.reCLM v).symm

theorem column_im_frame (hf : HolomorphicTuple K F) (x : X) (v : TX x) (j : Fin n) :
    (column F x v j).im = g.inner x (frame D F (Sum.inr j) x) v := by
  rw [frame,D.inner_gradient]
  exact (part ((hf j).1 x) Complex.imCLM v).symm

variable {ι : Type*} [Fintype ι]

def frameCombination (D : LeviCivitaData g) (F : X → Fin n → ℂ)
    (x : X) (p : ι → Fin n) (z : ι → ℂ) : TX x :=
  ∑ i, ((z i).re • frame D F (Sum.inl (p i)) x + (z i).im • frame D F (Sum.inr (p i)) x)

theorem column_combination (hf : HolomorphicTuple K F) (x : X) (p : ι → Fin n) (z : ι → ℂ)
    (j : Fin n) :
    column F x (frameCombination D F x p z) j = ∑ i, z i * rowGram D F x (p i) j := by
  unfold column frameCombination
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : frame D F (Sum.inr (p i)) x = K.J x (frame D F (Sum.inl (p i)) x) :=
    (congrFun (frame_rotate K hf _) x).symm
  rw [map_add,map_smul,map_smul,hv,(hf j).2 x]
  have he : column F x (frame D F (Sum.inl (p i)) x) j = rowGram D F x (p i) j :=
    Complex.ext (column_re_frame K hf _ _ _) (column_im_frame K hf _ _ _)
  unfold column at he
  rw [he,Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

theorem inner_combination (hf : HolomorphicTuple K F) (x : X) (p : ι → Fin n) (z : ι → ℂ)
    (v : TX x) :
    g.inner x v (frameCombination D F x p z) = (∑ i, conj (z i) * column F x v (p i)).re := by
  rw [frameCombination,map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,column_re_frame K hf,column_im_frame K hf,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    g.symm x v (frame D F (Sum.inl (p i)) x),g.symm x v (frame D F (Sum.inr (p i)) x)]
  ring

theorem rowGram_posSemidef (hf : HolomorphicTuple K F) (x : X) :
    (rowGram D F x)ᵀ.PosSemidef := by
  have hh : (rowGram D F x)ᵀ.IsHermitian := by
    have hv (i : Fin n) : frame D F (Sum.inr i) x = K.J x (frame D F (Sum.inl i) x) :=
      (congrFun (frame_rotate K hf _) x).symm
    unfold Matrix.IsHermitian
    ext i j
    apply Complex.ext
    · exact g.symm _ _ _
    · simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,Complex.star_def,
        Complex.conj_im,rowGram,hv,K.skew,neg_neg]
      rw [g.symm x _ (K.J x _),K.skew]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,fun z => ?_⟩
  refine Complex.nonneg_iff.mpr ⟨?_,(hh.im_star_dotProduct_mulVec_self z).symm⟩
  let w := frameCombination D F x id z
  have he : (rowGram D F x)ᵀ *ᵥ z = column F x w := by
    funext j
    rw [Matrix.mulVec,dotProduct,column_combination K hf]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  change 0 ≤ (∑ i, conj (z i) * column F x w (id i)).re
  rw [← inner_combination K hf]
  change 0 ≤ g.inner x w w
  by_cases hw : w = 0
  · simp [hw]
  exact (g.pos x w hw).le

def complexVolume (D : LeviCivitaData g) (F : X → Fin n → ℂ) (x : X) :=
  (rowGram D F x).det.re

theorem rowGram_det (hf : HolomorphicTuple K F) (x : X) :
    0 ≤ complexVolume D F x ∧ (rowGram D F x).det = (complexVolume D F x : ℂ) := by
  have h := (rowGram_posSemidef K hf x).det_nonneg
  rw [Matrix.det_transpose,Complex.nonneg_iff] at h
  exact ⟨h.1,Complex.ext rfl h.2.symm⟩

theorem column_cofactor (hf : HolomorphicTuple K F) (x : X) (i : Fin n) (ζ : ℂ) :
    column F x (cofactor D F i ζ x) = complexVolume D F x • Pi.single i ζ := by
  funext j
  change column F x (frameCombination D F x (fun σ : Perm (Fin n) => σ i)
    (fun σ => ζ * signedProduct (rowGram D F x) i σ)) j = _
  rw [column_combination K hf]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,signedProduct_pair,(rowGram_det K hf x).2,Pi.smul_apply,Complex.real_smul]
  by_cases h : i = j
  · simp [h,mul_comm]
  · simp [h]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
