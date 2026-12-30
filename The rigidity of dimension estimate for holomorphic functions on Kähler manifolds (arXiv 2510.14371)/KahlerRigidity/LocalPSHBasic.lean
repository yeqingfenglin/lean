import KahlerRigidity.EnvelopeBasic

/-!
# Local smooth approximation with a uniform plane trace bound
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

/-- On a fixed neighborhood, smooth approximations to all precisions admit
the same positive lower bound for the complex Hessian. -/
def LocalSmoothable (V : X → ℝ) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → ∃ φ : X → ℝ, ContMDiffOn Iᵣ R ∞ φ W ∧
      ∀ y ∈ W, |φ y - V y| < δ ∧ ∀ v, ε * g.inner y v v ≤ K.planeTrace φ y v

end KahlerRigidity.Liu.ParallelComplexStructure
