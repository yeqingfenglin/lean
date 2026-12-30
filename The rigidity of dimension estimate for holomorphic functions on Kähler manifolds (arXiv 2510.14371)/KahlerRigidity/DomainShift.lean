import KahlerRigidity.WeightedCaccioppoliTests
import KahlerRigidity.WeightedComplex

/-!
# Comparing two weighted adjoints

Changing the weight by β introduces a first order error controlled by
the energy of β on one complex line. This will absorb the boundary
cutoff cost on a relatively compact sublevel.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


theorem adjoint_shift (D : LeviCivitaData g)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hβ : ContMDiff Iᵣ R ∞ β) (V : TM) (x : X) :
    adjoint D (θ + β) V x = adjoint D θ V x + mvfderiv Iᵣ β x (V x) := by
  rw [adjoint,adjoint,mvfderiv_add ((hθ x).mdifferentiableAt (by simp))
    ((hβ x).mdifferentiableAt (by simp)),add_apply,add_assoc]

theorem weightedLaplacian_shift
    (hθ : ContMDiff Iᵣ R ∞ θ) (hβ : ContMDiff Iᵣ R ∞ β) (a b : X → ℝ) (x : X) :
    ‖weightedLaplacian K (θ + β) a b x‖^2 ≤
      2*‖weightedLaplacian K θ a b x‖^2 + 2*planeEnergy K β x (dbar K a b x) := by
  have e (u v : ℝ) : (u + v)^2 ≤ 2*u^2 + 2*v^2 := by nlinarith [sq_nonneg (u-v)]
  simp only [weightedLaplacian_norm,adjoint_shift D hθ hβ,planeEnergy]
  refine (add_le_add (e _ _) (e _ _)).trans_eq ?_
  ring

theorem weightedLaplacian_eq_zero_off (θ : X → ℝ) (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b) {x : X} (hx : x ∉ tsupport (dbar K a b)) :
    weightedLaplacian K θ a b x = 0 := by
  have h := dbar_smooth K ha hb
  have hrot : x ∉ tsupport (rotate K (dbar K a b)) := by
    intro h'
    refine hx (closure_minimal ?_ (isClosed_tsupport _) h')
    intro y hy
    by_contra hn
    exact hy (by rw [rotate,image_eq_zero_of_notMem_tsupport hn,map_zero])
  change (adjoint D θ (dbar K a b) x : ℂ) - Complex.I *
    adjoint D θ (rotate K (dbar K a b)) x = 0
  rw [adjoint_zero_off D θ h hx, adjoint_zero_off D θ (rotate_smooth K h) hrot]
  simp

theorem weightedLaplacian_congr {ψ : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a)
    (hb : ContMDiff Iᵣ R ∞ b)
    (he : ∀ x ∈ tsupport (dbar K a b), θ =ᶠ[𝓝 x] ψ) :
    weightedLaplacian K θ a b = weightedLaplacian K ψ a b := by
  funext x
  by_cases hx : x ∈ tsupport (dbar K a b)
  · simp only [weightedLaplacian,adjoint,Poincare.mvfderiv_eq_of_eventuallyEq (he x hx)]
  rw [weightedLaplacian_eq_zero_off K θ ha hb hx, weightedLaplacian_eq_zero_off K ψ ha hb hx]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
