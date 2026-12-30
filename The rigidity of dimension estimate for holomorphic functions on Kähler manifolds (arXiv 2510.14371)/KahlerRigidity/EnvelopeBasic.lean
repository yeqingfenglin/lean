import KahlerRigidity.ContactMaximum

/-!
# Locally uniform strict plurisubharmonicity in the viscosity sense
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


/-- Around every point, a single positive lower bound works for every
smooth upper test and every complex line at every nearby point. -/
def StrictViscosity (V : X → ℝ) : Prop :=
  ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 x, ∀ φ : X → ℝ,
    SmoothGerm m φ y → IsLocalMax (V - φ) y →
      ∀ v, ε * g.inner y v v ≤ K.planeTrace φ y v

end KahlerRigidity.Liu.ParallelComplexStructure
