import KahlerRigidity.VectorBochnerFlux

/-!
# Weighted Green identity for tangent fields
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

variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_weight (g : RiemannianMetric m X)
    (hθ : ContMDiff Iᵣ R ∞ θ) {f : X → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Integrable (fun x => f x * Real.exp (-θ x)) g.volumeMeasure :=
  (hf.mul hθ.continuous.neg.rexp).integrable_of_hasCompactSupport hc.mul_right

theorem integrable_inner (g : RiemannianMetric m X)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (hc : HasCompactSupport W) :
    Integrable (fun x => g.inner x (V x) (W x) * Real.exp (-θ x)) g.volumeMeasure := by
  have h : ContMDiff Iᵣ R ∞ (fun x => g.inner x (V x) (W x)) :=
    fun x => (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hW)
      (x := x)).self_of_nhds
  apply integrable_weight g hθ h.continuous
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

theorem integrable_energy (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (hc : HasCompactSupport W) :
    Integrable (fun x => energy K V W x * Real.exp (-θ x)) g.volumeMeasure :=
  integrable_weight g hθ (energy_smooth K hV hW).continuous (energy_support K V hW hc)

theorem integrable_adjoint (D : LeviCivitaData g)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport V) :
    Integrable (fun x => UniformWeight.adjoint D θ V x * Real.exp (-θ x)) g.volumeMeasure :=
  integrable_weight g hθ (UniformWeight.adjoint_smooth D hθ hV).continuous
    (UniformWeight.adjoint_support D θ hV hc)

variable [PreconnectedSpace X]

theorem integral_adjoint_zero (D : LeviCivitaData g)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport V) :
    (∫ x, UniformWeight.adjoint D θ V x * Real.exp (-θ x) ∂g.volumeMeasure) = 0 := by
  simpa [mvfderiv_const] using UniformWeight.integral_mul_adjoint D
    (contMDiff_const (c := (1:ℝ))) hθ hV hc

theorem green (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (hc : HasCompactSupport W) :
    (∫ x, g.inner x (V x) (weightedLaplacian K θ W x) * Real.exp (-θ x)
      ∂g.volumeMeasure) =
      (1/2) * ∫ x, energy K V W x * Real.exp (-θ x) ∂g.volumeMeasure := by
  have h := integral_adjoint_zero D hθ (pairFlux_smooth K hV hW) (pairFlux_support K V hW hc)
  have h₁ := integrable_inner g hθ hV (weightedLaplacian_smooth K hθ hW)
    (weightedLaplacian_support K θ hW hc)
  have h₂ := (integrable_energy K hθ hV hW hc).const_mul (1/2)
  simp only [adjoint_pairFlux K θ hV hW,sub_mul,mul_assoc (1/2:ℝ)] at h
  rw [integral_sub h₁ h₂,integral_const_mul,sub_eq_zero] at h
  exact h

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
