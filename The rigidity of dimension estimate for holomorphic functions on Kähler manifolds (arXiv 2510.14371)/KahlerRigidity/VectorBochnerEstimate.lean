import KahlerRigidity.VectorBochnerSquare
import KahlerRigidity.VectorBochnerDriftDerivative
import KahlerRigidity.VectorBochnerCurvature
import KahlerRigidity.VectorBochnerHessian

/-!
# The tangent-bundle Bochner formula with a scalar weight

The two real divergences cancel the second derivatives apart from the
curvature commutator. The remaining square uses Dolbeault closedness.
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

theorem bochner_identity (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    let e := g.orthonormalBasis x
    (1/2)*energy K (weightedLaplacian K θ V) V x -
      UniformWeight.adjoint D θ (driftFlux K hV) x =
      hessianEnergy K θ V x + curvatureEnergy K V x +
        ∑ i, ∑ j, cross K V x (e i) (e j) := by
  intro e
  have he : curvatureEnergy K V x =
      ∑ i, ∑ j, (secondForm K V x (e i) (e j) (e i) (dbar K V x (e j)) -
        secondForm K V x (e j) (e i) (e i) (dbar K V x (e j))) := by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      (secondForm_comm K hV x _ _ _ _).symm
  have hs : (∑ j, ∑ i, secondForm K V x (e j) (e i) (e i) (dbar K V x (e j))) =
      ∑ i, ∑ j, secondForm K V x (e j) (e i) (e i) (dbar K V x (e j)) := Finset.sum_comm
  rw [energy_half,adjoint_driftFlux,he]
  simp only [laplacian_derivative K hθ hV,hessianEnergy,cross,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,e] at hs ⊢
  linarith only [hs]

theorem bochner_pointwise (hb : K.NonnegativeBisectional)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) {B : ℝ} (hle : ∀ v, B * g.inner x v v ≤ K.planeTrace θ x v) :
    B * energy K V V x ≤
      2 * ((1/2)*energy K (weightedLaplacian K θ V) V x -
        UniformWeight.adjoint D θ (driftFlux K hV) x) := by
  rw [bochner_identity K hθ hV]
  exact (hessianEnergy_lower K hθ V x hle).trans (mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (curvatureEnergy_nonneg K hb V x))
      (le_add_of_nonneg_right (cross_sum_nonnegative K hV x))) (by norm_num))

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
