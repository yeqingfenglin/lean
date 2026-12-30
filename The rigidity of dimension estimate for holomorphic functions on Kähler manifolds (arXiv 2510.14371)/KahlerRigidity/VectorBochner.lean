import KahlerRigidity.VectorBochnerEstimate
import KahlerRigidity.VectorBochnerGreen

/-!
# Weighted basic estimate for compactly supported tangent fields

The test field is arbitrary. The weight need only have the stated
pointwise lower bound for its Levi form, with no uniform positive
lower bound required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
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
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

theorem bochner (hb : K.NonnegativeBisectional) (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V)
    {B : X → ℝ} (hB : Continuous B)
    (hle : ∀ x v, B x * g.inner x v v ≤ K.planeTrace θ x v) :
    (∫ x, B x * energy K V V x * Real.exp (-θ x) ∂g.volumeMeasure) ≤
      2 * ∫ x, g.inner x (weightedLaplacian K θ V x) (weightedLaplacian K θ V x) *
        Real.exp (-θ x) ∂g.volumeMeasure := by
  let Z := weightedLaplacian K θ V
  have hZ := weightedLaplacian_smooth K hθ hV
  have hF := drift_smooth K hV
  have hcF := drift_support K hV hc
  have h₁ := (integrable_energy K hθ hZ hV hc).const_mul (1/2)
  have h₂ := integrable_adjoint D hθ hF hcF
  have h₃ := integrable_weight g hθ (hB.mul (energy_smooth K hV hV).continuous)
    (energy_support K V hV hc).mul_left
  refine (integral_mono h₃ ((h₁.sub h₂).const_mul 2) ?_).trans_eq ?_
  · intro x
    have h := mul_le_mul_of_nonneg_right (bochner_pointwise K hb hθ hV x (hle x))
      (Real.exp_pos (-θ x)).le
    simp only [Pi.mul_apply,Pi.sub_apply]
    simpa only [mul_assoc,sub_mul] using h
  simp only [Pi.sub_apply]
  rw [integral_const_mul,integral_sub h₁ h₂,integral_const_mul,
    integral_adjoint_zero D hθ hF hcF,sub_zero,green K hθ hZ hV hc]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
