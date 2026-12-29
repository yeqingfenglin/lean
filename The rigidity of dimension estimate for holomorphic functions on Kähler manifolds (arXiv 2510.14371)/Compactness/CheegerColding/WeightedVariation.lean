import CheegerColding.MeanBound
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A uniform variation estimate for a weighted push-forward
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open scoped ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {o : X} {r C A : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : X → E} {W : X → ℝ}

/-- The test-function estimate is relative to the source ball, including
when its volume tends to zero along a collapsing sequence. -/
structure WeightedVariation (μ : Measure X) (o : X) (r : ℝ)
    (U : X → E) (W : X → ℝ) (C A : ℝ) : Prop where
  map : Continuous U
  weight : Continuous W
  range : ∀ x ∈ ball o r, W x ∈ Icc 0 C
  nonneg : 0 ≤ A
  bound : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → (∀ z, ψ z ∈ Icc 0 1) → ∀ v : E, ‖v‖ ≤ 1 →
    (∫ x in ball o r, W x * fderiv ℝ ψ (U x) v ∂μ) ≤ A * μ.real (ball o r)

theorem WeightedVariation.abs_bound (h : WeightedVariation μ o r U W C A)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hq : ∀ z, ψ z ∈ Icc 0 1) {v : E} (hv : ‖v‖ ≤ 1) :
    |∫ x in ball o r, W x * fderiv ℝ ψ (U x) v ∂μ| ≤ A * μ.real (ball o r) := by
  refine abs_le.mpr ⟨?_,h.bound ψ hψ hq v hv⟩
  have hn := h.bound ψ hψ hq (-v) (by rwa [norm_neg])
  simp only [map_neg,mul_neg,integral_neg] at hn
  exact neg_le.mp hn

end CheegerColding