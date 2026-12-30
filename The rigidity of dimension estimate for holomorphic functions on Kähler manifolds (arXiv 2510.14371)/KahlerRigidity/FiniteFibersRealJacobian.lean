import KahlerRigidity.JacobianRank
import PoincareLib.Geometry.Riemannian.Measure.HausdorffDensity

/-!
# The intrinsic change-of-variables factor

The matrix of a holomorphic map in real coordinates is the mixed
Gram matrix of its real-component gradients and the coordinate
vectors of the source chart. The resulting identity is valid also
at critical points.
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

open scoped Matrix
local notation "V" => EuclideanSpace ℝ (Fin m)

def realCoords (e : Fin m ≃ Idx) : E ≃L[ℝ] V :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i => Sum.elim (fun j => (z j).re) (fun j => (z j).im) (e i))
    invFun t := fun j => ⟨t (e.symm (Sum.inl j)), t (e.symm (Sum.inr j))⟩
    left_inv z := by
      funext j
      simp
    right_inv t := by
      ext i
      cases hi : e i with
      | inl j =>
        have h : e.symm (Sum.inl j) = i := by rw [← hi,e.symm_apply_apply]
        simp [hi,h]
      | inr j =>
        have h : e.symm (Sum.inr j) = i := by rw [← hi,e.symm_apply_apply]
        simp [hi,h]
    map_add' z w := by
      ext i
      cases hi : e i <;> simp [hi]
    map_smul' a z := by
      ext i
      cases hi : e i <;> simp [hi] }

open private part from KahlerRigidity.UniformWeight

theorem realCoords_frame (hf : HolomorphicTuple K F) (e : Fin m ≃ Idx)
    (x : X) (v : TX x) (i : Fin m) :
    realCoords e (mvfderiv Iᵣ F x v) i = g.inner x (frame D F (e i) x) v := by
  rw [← column_eq K hf]
  change Sum.elim (fun j => (column F x v j).re) (fun j => (column F x v j).im) (e i) = _
  cases e i with
  | inl j =>
    rw [frame,D.inner_gradient]
    exact (part ((hf j).1 x) Complex.reCLM v).symm
  | inr j =>
    rw [frame,D.inner_gradient]
    exact (part ((hf j).1 x) Complex.imCLM v).symm

private theorem mixed_gram {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (b : Module.Basis (Fin m) ℝ Y) (L : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (u v : Fin m → Y) :
    (Matrix.of (fun i j => L (u i) (v j))).det ^ 2 =
      (Matrix.of (fun i j => L (u i) (u j))).det *
      (Matrix.of (fun i j => L (v i) (v j))).det := by
  let T (w : Fin m → Y) := b.constr ℝ w
  have h (w : Fin m → Y) (i : Fin m) : T w (b i) = w i := by simp [T]
  have he (w : Fin m → Y) := pairing_both b L (T w)
  have hu := he u
  have hv := he v
  simp only [h] at hu hv
  have huv : Matrix.of (fun i j => L (u i) (v j)) =
      rows b (T u) * Matrix.of (fun i j => L (b i) (b j)) * (rows b (T v))ᵀ := by
    rw [← pairing_left]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,h,rows,Matrix.transpose_apply,LinearMap.toMatrix_apply]
    have he' := congrArg (L (u i)) (b.sum_repr (T v (b j)))
    rw [h] at he'
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,h] using he'.symm
  rw [huv,hu,hv]
  simp only [Matrix.det_mul,Matrix.det_transpose]
  ring

theorem jacSq_param (hf : HolomorphicTuple K F) (e : Fin m ≃ Idx)
    {p : V → X} {z : V} (hp : MDifferentiableAt Iᵣ Iᵣ p z) :
    |(fderiv ℝ (realCoords e ∘ F ∘ p) z).det| =
      g.pullbackVolumeDensity p z * Real.sqrt (jacSq D F (p z)) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let T := fderiv ℝ (realCoords e ∘ F ∘ p) z
  let u (i : Fin m) := frame D F (e i) (p z)
  let v (i : Fin m) := mfderiv Iᵣ Iᵣ p z (b i)
  have hs : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hf j).1
  have hd : MDifferentiableAt Iᵣ 𝓘(ℝ,E) F (p z) := (hs _).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) Iᵣ (realCoords e) (F (p z)) :=
    (realCoords e).differentiableAt.mdifferentiableAt
  have hm : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap =
      Matrix.of (fun i j => g.inner (p z) (u i) (v j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.coe_toBasis]
    change T (b j) i = g.inner (p z) (frame D F (e i) (p z)) (v j)
    rw [← realCoords_frame K hf]
    unfold T v
    rw [← mfderiv_eq_fderiv,mfderiv_comp z he (hd.comp z hp),mfderiv_comp z hd hp]
    rw [mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv]
    rfl
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  let L : TX (p z) →ₗ[ℝ] TX (p z) →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.inner (p z)).toLinearMap
  let b' : Module.Basis (Fin m) ℝ (TX (p z)) := b.toBasis
  have hu : (Matrix.of fun i j => L (u i) (u j)).det = jacSq D F (p z) :=
    Matrix.det_submatrix_equiv_self e (gram g (frame D F) (p z))
  have h := mixed_gram b' L u v
  rw [hu] at h
  change |LinearMap.det T.toLinearMap| = _
  rw [← LinearMap.det_toMatrix b.toBasis,hm,← Real.sqrt_sq_eq_abs,
    show (Matrix.of (fun i j => g.inner (p z) (u i) (v j))).det^2 = _ from h,
    Real.sqrt_mul (jacSq_nonneg _ _ _),mul_comm]
  rfl

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
