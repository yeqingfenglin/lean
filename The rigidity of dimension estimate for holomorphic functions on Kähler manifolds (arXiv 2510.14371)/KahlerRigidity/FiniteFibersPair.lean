import KahlerRigidity.FiniteFibersPiola

/-!
# Pointwise cofactor identities for a pair of holomorphic functions

The complex Gram determinant is the squared norm of the complex
Jacobian on a surface. The cofactor rows pair with the four component
gradients as the determinant times the identity. Their squared norms
only involve this determinant and a single gradient.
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

def pairDet (x : X) (a c : TX x) : ℝ :=
  g.inner x a a * g.inner x c c - (g.inner x a c)^2 - (g.inner x a (K.J x c))^2

def pairRow (x : X) (a c : TX x) : TX x :=
  g.inner x c c • a - g.inner x a c • c - g.inner x a (K.J x c) • K.J x c

theorem pairDet_symm (x : X) (a c : TX x) : pairDet K x c a = pairDet K x a c := by
  rw [pairDet,pairDet,g.symm x c a,g.symm x c (K.J x a),K.skew]
  ring

theorem pairDet_rotate (x : X) (a c : TX x) :
    pairDet K x (K.J x a) c = pairDet K x a c := by
  rw [pairDet,pairDet,K.isometry,K.isometry,K.skew]
  ring

theorem pairRow_same (x : X) (a c : TX x) :
    g.inner x a (pairRow K x a c) = pairDet K x a c := by
  simp only [pairRow,pairDet,map_sub,map_smul,smul_eq_mul]
  ring

theorem pairRow_rotate (x : X) (a c : TX x) :
    g.inner x (K.J x a) (pairRow K x a c) = 0 := by
  simp only [pairRow,map_sub,map_smul,smul_eq_mul,K.skew,K.inner_rotate_self,K.sq,map_neg]
  ring

theorem pairRow_other (x : X) (a c : TX x) :
    g.inner x c (pairRow K x a c) = 0 := by
  simp only [pairRow,map_sub,map_smul,smul_eq_mul,K.inner_rotate_self,g.symm x c a]
  ring

theorem pairRow_other_rotate (x : X) (a c : TX x) :
    g.inner x (K.J x c) (pairRow K x a c) = 0 := by
  simp only [pairRow,map_sub,map_smul,smul_eq_mul,K.skew,K.inner_rotate_self,K.sq,map_neg]
  rw [g.symm x c (K.J x a),K.skew]
  ring

theorem pairRow_square (x : X) (a c : TX x) :
    g.inner x (pairRow K x a c) (pairRow K x a c) = pairDet K x a c * g.inner x c c := by
  conv_lhs => arg 1; unfold pairRow
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    pairRow_same,pairRow_other,pairRow_other_rotate]
  ring

theorem pairDet_nonneg (x : X) (a c : TX x) : 0 ≤ pairDet K x a c := by
  by_cases h : c = 0
  · simp [pairDet,h]
  apply nonneg_of_mul_nonneg_left _ (g.pos x c h)
  rw [← pairRow_square]
  by_cases he : pairRow K x a c = 0
  · simp [he]
  exact (g.pos x _ he).le

theorem pairCofactor_eq (hf : HolomorphicTuple K F) (i : Idx) (j : Fin n) (x : X) :
    pairCofactor D F i j x =
      pairRow K x (frame D F i x) (frame D F (Sum.inl j) x) := by
  have h : K.J x (frame D F (Sum.inl j) x) = frame D F (Sum.inr j) x :=
    congrFun (frame_rotate K hf j) x
  simp only [pairCofactor,pairRow,h]

theorem pairCofactor_rotate (hf : HolomorphicTuple K F) (i j : Fin n) (x : X) :
    pairCofactor D F (Sum.inr i) j x = K.J x (pairCofactor D F (Sum.inl i) j x) := by
  have h : K.J x (frame D F (Sum.inl i) x) = frame D F (Sum.inr i) x :=
    congrFun (frame_rotate K hf i) x
  rw [pairCofactor_eq K hf,pairCofactor_eq K hf,← h]
  unfold pairRow
  rw [K.isometry,K.skew,map_sub,map_sub,map_smul,map_smul,map_smul,K.sq]
  module

theorem pairCofactor_norm (hf : HolomorphicTuple K F) (i : Idx) (j : Fin n) (x : X) :
    g.inner x (pairCofactor D F i j x) (pairCofactor D F i j x) =
      pairDet K x (frame D F i x) (frame D F (Sum.inl j) x) *
        g.inner x (frame D F (Sum.inl j) x) (frame D F (Sum.inl j) x) := by
  rw [pairCofactor_eq K hf,pairRow_square]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
