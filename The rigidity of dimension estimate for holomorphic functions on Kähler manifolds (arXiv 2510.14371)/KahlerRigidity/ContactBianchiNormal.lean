import KahlerRigidity.ContactBianchiDefs
import PoincareLib.Geometry.Riemannian.Curvature.IntrinsicCalculus
import PoincareLib.Geometry.Riemannian.Curvature.Derivative
import PoincareLib.Geometry.Riemannian.Tensor.Commutation.SecondDerivative
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.Transport.Jets

/-! # Normal extensions and differentiation of tensors in these extensions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 n)
local notation "I₀" => 𝓡 n

/-- A prescribed tangent vector extends smoothly near the chosen point with
zero covariant derivative there in every direction. -/
theorem normal_field (D : LeviCivitaData g) (x : X) (w : T x) :
    ∃ W : (y : X) → T y,
      (∀ᶠ y in 𝓝 x, ContMDiffAt I₀ ((𝓡 n).prod I₀) ∞ (T% W) y) ∧ W x = w ∧
      ∀ a, D.connection W x a = 0 := by
  obtain ⟨_,Y,_,_,hY,hy,_,hd,_⟩ := D.exists_radialParallelField x w
  refine ⟨fieldFromCenteredCoordinates x Y,?_,hy,hd⟩
  filter_upwards [(isOpen_extChartAt_source (I := I₀) x).mem_nhds (mem_extChartAt_source x)]
    with y hy
  exact contMDiffAt_fieldFromCenteredCoordinates x hY.contDiffAt hy

/-- The first covariant derivative of the curvature is a smooth tensor. -/
theorem smooth_dR (D : LeviCivitaData g) :
    IsSmoothCovariantTensor (D.covariantTensorDerivative D.riemannEvaluation) :=
  D.covariantTensorDerivative_isSmooth D.riemannEvaluation_isSmooth_manifold

/-- With normal extensions, the derivative of a tensor evaluation gives
its covariant derivative without any correction terms. -/
theorem normal_tensor_derivative (D : LeviCivitaData g)
    {k : ℕ} {S : CovariantTensorEvaluation n X k} (hS : IsSmoothCovariantTensor S)
    (x : X) (a : T x) (W : Fin k → (y : X) → T y)
    (hW : ∀ i, ContMDiffAt I₀ ((𝓡 n).prod I₀) ∞ (T% (W i)) x)
    (hN : ∀ i, D.connection (W i) x a = 0) :
    D.covariantTensorDerivative S x (Fin.cons a (fun i => W i x)) =
      mvfderiv I₀ (fun y => S y (fun i => W i y)) x a := by
  rw [D.covariantTensorDerivative_on_fields hS W x
    (fun i => (hW i).mdifferentiableAt (by simp)) a]
  obtain ⟨A,hA⟩ := hS.1 x
  have hz : ∑ i, S x (Function.update (fun j => W j x) i (D.connection (W i) x a)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hN, hA]
    exact A.map_coord_zero i (Function.update_self _ _ _)
  rw [hz,sub_zero]

end KahlerRigidity.Liu.ParallelComplexStructure
