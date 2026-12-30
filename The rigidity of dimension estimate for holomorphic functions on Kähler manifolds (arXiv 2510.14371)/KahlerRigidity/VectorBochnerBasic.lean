import KahlerRigidity.ContactFields
import PoincareLib.Geometry.Riemannian.Tensor.Operations

/-!
# Weighted Dolbeault operator on the holomorphic tangent bundle

We use the real tangent bundle with its parallel complex structure.
The differential is twice the antilinear part of the covariant
derivative, and the adjoint contracts against a real orthonormal basis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : TM} {θ : X → ℝ} {x : X}

def dbar (V : TM) (x : X) : TX x →L[ℝ] TX x :=
  D.connection V x + (K.J x).comp ((D.connection V x).comp (K.J x))

theorem dbar_apply (V : TM) (x : X) (v : TX x) :
    dbar K V x v = D.connection V x v + K.J x (D.connection V x (K.J x v)) := rfl

theorem dbar_anti (V : TM) (x : X) (v : TX x) :
    dbar K V x (K.J x v) = -K.J x (dbar K V x v) := by
  rw [dbar_apply,dbar_apply,K.sq,map_neg,map_neg,map_add,K.sq]
  abel

def energy (V W : TM) (x : X) : ℝ :=
  ∑ i, g.inner x (dbar K V x (g.orthonormalBasis x i))
    (dbar K W x (g.orthonormalBasis x i))

def nabla (V : TM) (x : X) (a b : TX x) : TX x :=
  let B := FiberBundle.extend H b
  D.connection (fun y => dbar K V y (B y)) x a -
    dbar K V x (D.connection B x a)

def weightedLaplacian (θ : X → ℝ) (V : TM) (x : X) : TX x :=
  -(∑ i, nabla K V x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) +
    dbar K V x (D.gradient θ x)

def form (V : TM) : CovariantTensorEvaluation m X 2 :=
  fun x v => g.inner x (dbar K V x (v 0)) (v 1)

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
