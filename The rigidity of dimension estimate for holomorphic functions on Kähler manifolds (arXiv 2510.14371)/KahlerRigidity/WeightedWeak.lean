import KahlerRigidity.UniformWeightPairing
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Resolvent

/-!
# The weighted weak equation and its local energy space
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable (K : ParallelComplexStructure D)

/-- Real test pairing for a complex-valued weighted harmonic function. -/
structure WeakSolution (φ : X → ℝ) (H : X → ℂ) : Prop where
  measurable : AEStronglyMeasurable H g.volumeMeasure
  integrable : Integrable (fun x => ‖H x‖^2 * Real.exp (-φ x)) g.volumeMeasure
  localLp : ∀ S : Set X, IsCompact S → MemLp H 2 (g.volumeMeasure.restrict S)
  equation : ∀ a b : X → ℝ, ContMDiff Iᵣ R ∞ a → ContMDiff Iᵣ R ∞ b →
    HasCompactSupport a → HasCompactSupport b →
    (∫ x, ⟪H x,weightedLaplacian K φ a b x⟫_ℝ * Real.exp (-φ x) ∂g.volumeMeasure) = 0

/-- A local energy lift after multiplication by any compact test. -/
def LocalEnergy (D : LeviCivitaData g) (u : X → ℝ) : Prop :=
  ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) → ∀ χ : EnergyTest D Ω,
    ∃ v : H1Zero D Ω, (toL2 D Ω v : X → ℝ) =ᵐ[g.volumeMeasure] fun x => χ x * u x

/-- The scalar distributional Laplace equation. -/
def WeakHarmonic (D : LeviCivitaData g) (u : X → ℝ) : Prop :=
  ∀ a : X → ℝ, ContMDiff Iᵣ R ∞ a → HasCompactSupport a →
    (∫ x, u x * D.laplacian a x ∂g.volumeMeasure) = 0

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
