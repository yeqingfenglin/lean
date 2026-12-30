import KahlerRigidity.JacobianDifferential

/-!
# Moving-frame trace identities

The rows of a matrix represent vectors in the variable frame. No
orthogonality or coordinate normalization of the frame is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X}
open scoped Matrix.Norms.Operator Matrix
local notation "Mat" => Matrix ι ι ℝ

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (b : Module.Basis ι ℝ E) (L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (T : E →ₗ[ℝ] E)

def rows : Mat := (LinearMap.toMatrix b b T)ᵀ

theorem pairing_left :
    Matrix.of (fun i j => L (T (b i)) (b j)) =
      rows b T * Matrix.of (fun i j => L (b i) (b j)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,rows,Matrix.transpose_apply,LinearMap.toMatrix_apply]
  have he := congrArg (fun z => L z (b j)) (b.sum_repr (T (b i)))
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul]
    using he.symm

theorem pairing_both :
    Matrix.of (fun i j => L (T (b i)) (T (b j))) =
      rows b T * Matrix.of (fun i j => L (b i) (b j)) * (rows b T)ᵀ := by
  rw [← pairing_left]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,rows,Matrix.transpose_apply,LinearMap.toMatrix_apply]
  have he := congrArg (fun z => L (T (b i)) z) (b.sum_repr (T (b j)))
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using he.symm

theorem rows_trace :
    Matrix.trace (rows b T) = LinearMap.trace ℝ E T := by
  rw [rows,Matrix.trace_transpose,LinearMap.trace_eq_matrix_trace ℝ b T]

theorem rows_trace_square :
    Matrix.trace (rows b T * rows b T) = LinearMap.trace ℝ E (T ∘ₗ T) := by
  rw [rows,← Matrix.transpose_mul,Matrix.trace_transpose,LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_comp b b b]

end Algebra

/-- The two terms quadratic in the connection enter with opposite signs. -/
theorem inverse_simplify (G A P C : Mat) (hg : Gᵀ = G) (h : IsUnit G.det) :
    (P + C + A * G * Aᵀ) * G⁻¹ -
      A * G * (G⁻¹ * (A * G + (A * G)ᵀ) * G⁻¹) =
      P * G⁻¹ + C * G⁻¹ - A * A := by
  have hcancel (B : Mat) : B * G * G⁻¹ = B := Matrix.mul_nonsing_inv_cancel_right G B h
  rw [Matrix.transpose_mul,hg]
  simp only [Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,
    hcancel]
  abel

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
