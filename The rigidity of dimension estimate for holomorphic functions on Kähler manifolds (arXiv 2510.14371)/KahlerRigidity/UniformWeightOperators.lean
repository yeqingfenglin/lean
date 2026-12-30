import KahlerRigidity.UniformWeightEstimate

/-!
# Real form of the weighted Dolbeault operators

The real vector representing the antiholomorphic differential of a + ib
is grad a + J grad b. Its squared length is the real energy used here.
The scalar adjoint uses volume density exp(-φ). In these conventions the
second order operator is nonnegative and agrees with the negative real
Laplacian on scalar functions for constant weights.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


def divergence (D : LeviCivitaData g) (V : TM) (x : X) : ℝ :=
  LinearMap.trace ℝ (TangentSpace Iᵣ x) (D.connection V x).toLinearMap

def adjoint (D : LeviCivitaData g) (φ : X → ℝ) (V : TM) (x : X) : ℝ :=
  -divergence D V x + mvfderiv Iᵣ φ x (V x)

def dbar (a b : X → ℝ) (x : X) : TangentSpace Iᵣ x :=
  D.gradient a x + K.J x (D.gradient b x)

def weightedLaplacian (φ a b : X → ℝ) (x : X) : ℂ :=
  adjoint D φ (dbar K a b) x -
    Complex.I * adjoint D φ (fun y => K.J y (dbar K a b y)) x

theorem weightedLaplacian_norm (φ a b : X → ℝ) (x : X) :
    ‖weightedLaplacian K φ a b x‖^2 =
      (adjoint D φ (dbar K a b) x)^2 +
      (adjoint D φ (fun y => K.J y (dbar K a b y)) x)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [weightedLaplacian,pow_two]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
