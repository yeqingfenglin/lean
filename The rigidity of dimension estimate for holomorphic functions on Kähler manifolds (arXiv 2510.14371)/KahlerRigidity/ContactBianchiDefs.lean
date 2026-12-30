import KahlerRigidity.LiuRicci
import PoincareLib.Geometry.Riemannian.Curvature.Calculus

/-! # Covariant derivatives of the Riemann tensor in real directions -/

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

/-- First covariant derivative with the direction in the leading slot. -/
def dR (D : LeviCivitaData g) (x : X) (a u v w z : T x) : ℝ :=
  D.covariantTensorDerivative D.riemannEvaluation x ![a,u,v,w,z]

/-- Second covariant derivative with the outer direction first. -/
def ddR (D : LeviCivitaData g) (x : X) (a b u v w z : T x) : ℝ :=
  D.covariantTensorDerivative (D.covariantTensorDerivative D.riemannEvaluation)
    x ![a,b,u,v,w,z]

end KahlerRigidity.Liu.ParallelComplexStructure
