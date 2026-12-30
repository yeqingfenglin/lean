import Applications.ConePotentialBasic
import KahlerRigidity.VectorProduct

/-!
# The weighted tangent-field estimate used on the cone scales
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



set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 (m+1)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))

def VectorSolve (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∀ (q : X) (r : ℝ), 0 < r → ∀ θ : X → ℝ, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ θ →
    (∀ x v, v ≠ 0 → 0 < K.planeTrace θ x v) →
    (∀ x ∈ ball q r, ∀ v, (1/r^2)*g.inner x v v ≤ K.planeTrace θ x v) →
    ∀ A : TM, ContMDiff Iᵣ IT ∞ (T% A) → tsupport A ⊆ ball q r →
    ∃ L : Module.End ℂ (X → ℂ), ∃ V : TM,
      (∀ f ∈ holomorphicAlgebra n, L f ∈ holomorphicAlgebra n) ∧
      (∀ f ∈ holomorphicAlgebra n, ∀ᵐ x ∂g.volumeMeasure,
        L f x = mvfderiv Iᵣ f x (V x)) ∧
      (∀ x, ∃ v : TangentSpace Iᵣ x, ∀ f ∈ holomorphicAlgebra n,
        L f x = mvfderiv Iᵣ f x v) ∧
      Integrable (fun x => g.inner x (V x - A x) (V x - A x) * Real.exp (-θ x))
        g.volumeMeasure ∧
      (∫ x, g.inner x (V x - A x) (V x - A x) * Real.exp (-θ x) ∂g.volumeMeasure)
        ≤ 2*r^2 * ∫ x, VectorWeight.energy K A A x * Real.exp (-θ x) ∂g.volumeMeasure

end CheegerColding.ConePotential
