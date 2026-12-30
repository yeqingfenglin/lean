import Applications.ConePotential
import KahlerRigidity.RadialContact

/-!
# Quantitative data for a radial potential on a ball
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))


/-- The errors in the value, complex Hessian lower bound, gradient
and average Hessian bounds are measured at the same scale. -/
structure Sharp (p : X) (R δ : ℝ) (u : X → ℝ) : Prop where
  smooth : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u
  laplacian : ∀ x ∈ ball p R, D.laplacian u x = (m:ℝ)+1
  value : ∀ x ∈ ball p R, |u x - (dist p x)^2/2| ≤ δ*R^2
  levi : ∀ x ∈ ball p R, ∀ v, (2 - δ)*g.inner x v v ≤ K.planeTrace u x v
  gradient : ∀ x ∈ ball p R,
    g.inner x (D.gradient u x) (D.gradient u x) ≤ 2*u x + δ*R^2
  hessianMean : MeanBound g.volumeMeasure (ball p R) (hessianError D u) δ
  gradientMean : MeanBound g.volumeMeasure (ball p R)
    (fun x => |g.inner x (D.gradient u x) (D.gradient u x) - (dist p x)^2|) (δ*R^2)

end CheegerColding.ConePotential
