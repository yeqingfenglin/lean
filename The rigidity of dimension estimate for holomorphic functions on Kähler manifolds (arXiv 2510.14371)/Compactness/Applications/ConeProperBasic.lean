import KahlerRigidity.RadialContact
import PoincareLib.Geometry.Riemannian.Measure.Basic
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence

/-!
# Global weighted approximation used for separation at infinity
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


/-- The lower trace bound is needed only at points where the gradient of
the compactly supported datum is nonzero. -/
def GlobalSolve (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ R : ℝ, 0 < R → ∀ χ φ : X → ℝ,
    ContMDiff Iᵣ IR ∞ χ → HasCompactSupport χ → ContMDiff Iᵣ IR ∞ φ →
    (∀ y v, v ≠ 0 → 0 < K.planeTrace φ y v) →
    (∀ y, D.gradient χ y ≠ 0 → ∀ v, (1/R^2)*g.inner y v v ≤ K.planeTrace φ y v) →
    ∃ f : X → ℂ, MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f ∧
      Integrable (fun y => ‖f y - (χ y:ℂ)‖^2 * Real.exp (-φ y)) g.volumeMeasure ∧
      (∫ y, ‖f y - (χ y:ℂ)‖^2 * Real.exp (-φ y) ∂g.volumeMeasure) ≤ Z * R^2 *
        ∫ y, g.inner y (D.gradient χ y) (D.gradient χ y) * Real.exp (-φ y) ∂g.volumeMeasure

end CheegerColding.ConePotential
