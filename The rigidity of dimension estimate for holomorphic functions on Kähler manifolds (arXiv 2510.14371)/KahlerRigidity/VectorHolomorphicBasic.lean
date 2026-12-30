import KahlerRigidity.VectorPairs

/-!
# Distributional holomorphicity of tangent fields
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

/-- Annihilation of compactly supported linear tests that admit a bound
in terms of the antiholomorphic derivative alone. -/
def WeakHolomorphic (θ : X → ℝ) (V : TM) : Prop :=
  ∀ Z : TM, ContMDiff Iᵣ IT ∞ (T% Z) → HasCompactSupport Z →
    ∀ M : ℝ, 0 ≤ M →
    (∀ A : TM, ContMDiff Iᵣ IT ∞ (T% A) → HasCompactSupport A →
      massPair g θ A Z ^ 2 ≤ M * dirPair K θ A A) →
    massPair g θ V Z = 0

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
