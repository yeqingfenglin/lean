import KahlerRigidity.FiniteFibersMinor

/-!
# Realification of the complex volume

A block shear over the complex numbers makes the real Gram matrix
block triangular. Its determinant is the square of the determinant
of the Hermitian Gram matrix, also at singular points.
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

private theorem shear (A B : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks A B (-B) A).det =
      (A - Complex.I • B).det * (A + Complex.I • B).det := by
  let C := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let S : Matrix Idx Idx ℂ := Matrix.fromBlocks 1 C 0 1
  have h : S * Matrix.fromBlocks A B (-B) A =
      Matrix.fromBlocks (A - Complex.I • B) 0 (-B) (A + Complex.I • B) * S := by
    simp only [S,C,Matrix.fromBlocks_multiply,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,
      Matrix.smul_mul,Matrix.mul_smul,smul_neg,smul_sub,smul_smul,Complex.I_mul_I,neg_smul,
      one_smul]
    congr 1 <;> abel
  have he := congrArg Matrix.det h
  have hs : S.det = 1 := by simp [S]
  rwa [Matrix.det_mul,Matrix.det_mul,hs,one_mul,mul_one,Matrix.det_fromBlocks_zero₁₂] at he

theorem complexVolume_sq (hf : HolomorphicTuple K F) (x : X) :
    complexVolume D F x ^ 2 = jacSq D F x := by
  let A := rowGram D F x
  let U := frame D F
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j).re
  let C : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j).im
  have hv (i : Fin n) : U (Sum.inr i) x = K.J x (U (Sum.inl i) x) :=
    (congrFun (frame_rotate K hf _) x).symm
  have hp : B + Complex.I • C = A := by
    ext i j
    change ((A i j).re : ℂ) + Complex.I * (A i j).im = _
    rw [mul_comm,Complex.re_add_im]
  have hm : B - Complex.I • C = Aᵀ := by
    ext i j
    change ((A i j).re : ℂ) - Complex.I * (A i j).im = A j i
    have he : A j i = conj (A i j) := ((rowGram_posSemidef K hf x).1.apply i j).symm
    rw [he]
    apply Complex.ext <;> simp
  have h : Complex.ofRealHom.mapMatrix (gram g U x) = Matrix.fromBlocks B C (-C) B := by
    ext i j
    cases i <;> cases j
    · exact congrArg Complex.ofReal (g.symm x _ _)
    · exact congrArg Complex.ofReal (g.symm x _ _)
    · change (g.inner x (U (Sum.inr _) x) (U (Sum.inl _) x) : ℂ) =
        -(g.inner x (U (Sum.inr _) x) (U (Sum.inl _) x) : ℂ)
      rw [hv,hv,K.skew,g.symm x (K.J x _) _,Complex.ofReal_neg]
    · change (g.inner x (U (Sum.inr _) x) (U (Sum.inr _) x) : ℂ) =
        (g.inner x (U (Sum.inl _) x) (U (Sum.inl _) x) : ℂ)
      rw [hv,hv,K.isometry,g.symm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,pow_two]
  change _ = Complex.ofRealHom (gram g U x).det
  rw [RingHom.map_det,h,shear,hm,hp,Matrix.det_transpose]
  exact congrArg₂ (· * ·) (rowGram_det K hf x).2.symm (rowGram_det K hf x).2.symm

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
