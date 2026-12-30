import KahlerRigidity.DomainSupport

/-!
# Distributional equations on an open set

The solution is stored after multiplication by half of the target
weight. The additional potential β compensates for the cost of
cutoffs near the boundary. No boundary regularity is assumed.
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
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {φ β θ a b c d : X → ℝ}


structure DomainSolution (Ω : Set X) (θ β : X → ℝ) (H : X → ℂ) : Prop where
  bound : MemLp (fun x => halfWeight (θ - β) x • H x) 2 g.volumeMeasure
  equation : ∀ a b : EnergyTest D Ω,
    (∫ x, ⟪H x,weightedLaplacian K θ a b x⟫_ℝ * Real.exp (-θ x) ∂g.volumeMeasure) = 0

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem halfWeight_twisted (θ β : X → ℝ) (x : X) (z w : ℂ) :
    ⟪halfWeight (θ - β) x • z,halfWeight (θ + β) x • w⟫_ℝ =
      ⟪z,w⟫_ℝ * Real.exp (-θ x) := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,halfWeight,halfWeight,
    ← Real.exp_add,Pi.sub_apply,Pi.add_apply]
  rw [show -(θ x - β x)/2 + -(θ x + β x)/2 = -θ x by ring,mul_comm]

theorem twisted_test_memLp [SecondCountableTopology X] (ho : IsOpen Ω)
    (hφ : ContMDiffOn Iᵣ R ∞ φ Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω)
    (a b : EnergyTest D Ω) :
    MemLp (fun x => halfWeight φ x • weightedLaplacian K θ a b x) 2 g.volumeMeasure := by
  have hs := support_dbar_test K a b
  have hc := (dbar_support K a.hasCompactSupport b.hasCompactSupport).isCompact
  obtain ⟨Φ,hΦ,_,eΦ⟩ := weight_extension ho hφ hc hs
  obtain ⟨Θ,hΘ,_,eΘ⟩ := weight_extension ho hθ hc hs
  rw [← twisted_test_congr K a b eΦ eΘ]
  exact ((halfWeight_continuous hΦ.continuous).smul
    (weightedLaplacian_smooth K hΘ a.smooth b.smooth).continuous).memLp_of_hasCompactSupport
      (weightedLaplacian_support K Θ a.smooth b.smooth
        a.hasCompactSupport b.hasCompactSupport).smul_left

theorem domain_of_L2 {u : X → ℂ} (hu : MemLp u 2 g.volumeMeasure)
    (he : ∀ a b : EnergyTest D Ω,
      (∫ x, ⟪u x,halfWeight (θ + β) x • weightedLaplacian K θ a b x⟫_ℝ
        ∂g.volumeMeasure) = 0) :
    DomainSolution K Ω θ β (fun x => (halfWeight (θ - β) x)⁻¹ • u x) := by
  have heq (x : X) : halfWeight (θ-β) x • ((halfWeight (θ-β) x)⁻¹ • u x) = u x :=
    smul_inv_smul₀ (halfWeight_pos _ _).ne' _
  refine ⟨by simp only [heq]; exact hu,fun a b => ?_⟩
  simp_rw [← halfWeight_twisted θ β,heq]
  exact he a b

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
