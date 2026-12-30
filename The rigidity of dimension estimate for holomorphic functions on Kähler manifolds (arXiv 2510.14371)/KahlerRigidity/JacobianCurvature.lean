import KahlerRigidity.JacobianHessian
import KahlerRigidity.UniformWeightTrace
import PoincareLib.Geometry.Riemannian.Curvature.IntrinsicCalculus

/-!
# Curvature in the trace of the moving frame

With the curvature convention of the metric library the real trace of
the rotated curvature endomorphism is twice the Ricci form evaluated
on the underlying real vector.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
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

variable (K : ParallelComplexStructure D)

def curvatureMap (x : X) (v : TX x) : TX x →ₗ[ℝ] TX x where
  toFun w := D.curvature x v (K.J x v) (K.J x w)
  map_add' u w := by
    apply (g.inner_isInvertible x).injective
    ext z
    rw [map_add (g.inner x),add_apply]
    exact (congrArg (D.curvatureTensor x v (K.J x v) z) (map_add (K.J x) u w)).trans
      (D.curvatureTensor_add_last x _ _ _ _ _)
  map_smul' t w := by
    apply (g.inner_isInvertible x).injective
    ext z
    rw [RingHom.id_apply,map_smul (g.inner x),smul_apply,smul_eq_mul]
    exact (congrArg (D.curvatureTensor x v (K.J x v) z) (map_smul (K.J x) t w)).trans
      (D.curvatureTensor_smul_last x t _ _ _ _)

theorem curvatureMap_trace (x : X) (v : TX x) :
    LinearMap.trace ℝ _ (curvatureMap K x v) = 2 * D.ricci x v v := by
  rw [UniformWeight.trace_eq_sum g x, K.twice_ricci x]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact D.curvatureTensor_pair_swap x v (K.J x v) _ _

variable {U : ι → (y : X) → TangentSpace (𝓡 m) y} {A : (y : X) → TangentSpace (𝓡 m) y}

theorem second_trace (hu : ∀ i, SmoothField (U i) x) (ha : SmoothField A x)
    (h : IsUnit (gram g U x).det) (b : Module.Basis ι ℝ (TX x))
    (hb : ∀ i, b i = U i x)
    (hj : ∀ i, ∀ᶠ y in 𝓝 x, ∀ v, K.J y (D.connection (U i) y (K.J y v)) =
      D.connection (U i) y v) :
    Matrix.trace (second D A U x * (gram g U x)⁻¹) +
      Matrix.trace (second D (K.rotate A) U x * (gram g U x)⁻¹) =
      2 * D.ricci x (A x) (A x) := by
  let T := curvatureMap K x (A x)
  let L : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.inner x).toLinearMap
  have he : second D A U x + second D (K.rotate A) U x = rows b T * gram g U x := by
    have hp := pairing_left b L T
    simp_rw [hb] at hp
    refine Eq.trans ?_ hp
    ext i j
    simp only [second,Matrix.add_apply,Matrix.of_apply]
    rw [← add_apply,← map_add,K.ddField_anti_trace ha (hu i) (hj i),← K.curvature_J]
    rfl
  rw [← Matrix.trace_add, ← Matrix.add_mul, he,
    Matrix.mul_nonsing_inv_cancel_right _ _ h, rows_trace, curvatureMap_trace]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
