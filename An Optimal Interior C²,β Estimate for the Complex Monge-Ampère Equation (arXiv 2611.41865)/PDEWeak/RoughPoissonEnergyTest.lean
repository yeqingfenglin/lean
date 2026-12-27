import PDEWeak.RoughPoissonEnergyCore
import PDEWeak.RoughPoissonEnergyDual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Transposed Poisson equation on the whole space

The transposition argument uses compactly supported smooth test functions.
Consequently no choice of boundary condition is needed for the defect.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Metric Set MeasureTheory TopologicalSpace Filter PshLines Laplacian InnerProductSpace
open scoped Topology ContDiff ENNReal Distributions RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak.RoughPoisson

namespace Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "𝒯" => 𝓓((⊤ : Opens E), ℝ)

private def hess (a b : E) : 𝒯 →ₗ[ℝ] 𝒯 :=
  (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ a).toLinearMap.comp
    (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ b).toLinearMap

private theorem hess_apply (a b : E) (φ : 𝒯) (x : E) :
    hess a b φ x = fderiv ℝ (fderiv ℝ φ) x a b :=
  (testFunction_lineDerivCLM_lineDerivCLM_apply φ x a b).trans (realHessian_eq_fderiv φ x a b)

variable [FiniteDimensional ℝ E]
local notation "e" => stdOrthonormalBasis ℝ E

private def trace : 𝒯 →ₗ[ℝ] 𝒯 :=
  ∑ i, hess (e i) (e i)

private theorem trace_apply (φ : 𝒯) (x : E) :
    trace φ x = Δ (φ : E → ℝ) x := by
  simp only [trace, LinearMap.sum_apply, sum_apply, hess_apply, lap φ.contDiff, d2 φ.contDiff]

variable [MeasurableSpace E] [BorelSpace E]
local notation "𝓗" => Lp ℝ 2 (volume : Measure E)

private def incl : 𝒯 →ₗ[ℝ] 𝓗 where
  toFun φ := (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem incl_ae (φ : 𝒯) : incl φ =ᵐ[volume] (φ : E → ℝ) :=
  MemLp.coeFn_toLp (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

private theorem pairing (v : 𝓗) (φ : 𝒯) :
    ⟪v, incl φ⟫ = ∫ x, v x * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [incl_ae φ] with x hx
  rw [hx, Real.inner_apply, mul_comm]

private theorem incl_norm (φ : 𝒯) :
    ‖incl φ‖ ^ 2 = ∫ x, φ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pairing]
  refine integral_congr_ae ?_
  filter_upwards [incl_ae φ] with x hx
  rw [hx, sq]

private theorem norm_hess (a b : E) (φ : 𝒯) :
    ‖incl (hess a b φ)‖ ≤ ‖a‖ * ‖b‖ * ‖incl (trace φ)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, incl_norm, incl_norm]
  simp_rw [trace_apply, hess_apply]
  exact estimate φ.contDiff φ.hasCompactSupport a b

/-- Every square-integrable datum gives a square-integrable solution of
the transposed equation, with the directional norm bound. -/
theorem solve (a b : E) (w : 𝓗) :
    ∃ v : 𝓗, ‖v‖ ≤ ‖a‖ * ‖b‖ * ‖w‖ ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, v x * Δ φ x) = ∫ x, w x * fderiv ℝ (fderiv ℝ φ) x a b := by
  obtain ⟨v, hv, he⟩ := transpose (incl.comp trace) (incl.comp (hess a b))
    (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_hess a b) w
  refine ⟨v, hv, fun φ hφ hc => ?_⟩
  have h := he ⟨φ, hφ, hc, subset_univ _⟩
  simp only [LinearMap.comp_apply, pairing, trace_apply, hess_apply, TestFunction.coe_mk] at h
  exact h

end Energy
end PDEWeak.RoughPoisson
