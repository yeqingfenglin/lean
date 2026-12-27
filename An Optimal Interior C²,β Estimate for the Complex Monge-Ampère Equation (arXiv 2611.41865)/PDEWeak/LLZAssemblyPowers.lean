import PDEWeak.LLZCalabiDef

/-!
# Choosing the small loss in the trace estimate

The polynomial exponent of the Calabi estimate is fixed first. Choose
σ to make both the comparison trace loss and its amplification by this
polynomial small enough for the first Campanato estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Laplacian
open scoped ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.LLZAssembly

variable {n : ℕ} {β σ r : ℝ}
local notation "X" => ComplexModel n

private theorem exponent (n N : ℕ) (hβ : 0 < β) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ β/64 ∧ 3*(n:ℝ)*σ ≤ β/2 ∧
      3*(n:ℝ)^3*σ*(N:ℝ) ≤ β/64 := by
  let A := 1+3*(n:ℝ)+3*(n:ℝ)^3*(N:ℝ)
  have hA : 0 < A := by unfold A; positivity
  let σ := β/64/A
  have hσ : 0 < σ := by unfold σ; positivity
  have he : A*σ = β/64 := mul_div_cancel₀ _ hA.ne'
  have h1 : 0 ≤ 3*(n:ℝ)*σ := by positivity
  have h2 : 0 ≤ 3*(n:ℝ)^3*σ*(N:ℝ) := by positivity
  unfold A at he
  exact ⟨σ,hσ,by linarith,by linarith,by linarith⟩

private theorem power {C T : ℝ} {N : ℕ} (hC : 1 ≤ C) (hT : 1 ≤ T)
    (hσ : 0 < σ) (hsmall : 3*(n:ℝ)^3*σ*(N:ℝ) ≤ β/64)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ T*r^(-3*(n:ℝ)^3*σ) ∧
    C*(T*r^(-3*(n:ℝ)^3*σ))^N ≤ C*T^N*r^(-(β/64)) := by
  constructor
  · apply one_le_mul_of_one_le_of_one_le hT
    rw [← Real.rpow_zero r]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1
      (by linarith [show 0 ≤ 3*(n:ℝ)^3*σ by positivity])
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,← mul_assoc]
  have hC' := zero_lt_one.trans_le hC
  have hT' := zero_lt_one.trans_le hT
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
    (by linarith only [hsmall])) (by positivity)

theorem calabi_scale (hβ : 0 < β) (hβ1 : β < 1) (cal : LLZCalabi n) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/4 ∧ σ ≤ β/64 ∧ 3*(n:ℝ)*σ ≤ β/2 ∧
    ∀ T : ℝ, 1 ≤ T → ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ (b : ℝ) (v : X → ℝ), ContDiff ℝ ∞ v →
    (∀ x ∈ ball 0 (1/4), (complexHessian v x).PosDef ∧
      (complexHessian v x).det.re = b) →
    (∀ x ∈ closedBall 0 (1/8), (complexHessian v x).trace.re ≤ T*r^(-3*(n:ℝ)^3*σ) ∧
      ((complexHessian v x)⁻¹).trace.re ≤ T*r^(-3*(n:ℝ)^3*σ)) →
    (∀ x ∈ closedBall 0 (1/16), |Δ v x - Δ v 0| ≤ A*r^(-(β/64))*‖x‖) ∧
      |Δ v 0| ≤ A*r^(-(β/64)) := by
  obtain ⟨C,hC,N,h⟩ := cal
  obtain ⟨σ,hσ,hσβ,hσn,hsmall⟩ := exponent n N hβ
  refine ⟨σ,hσ,by linarith,hσβ,hσn,?_⟩
  intro T hT
  refine ⟨C*T^N, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT),?_⟩
  intro r hr hr1 b v hv he ht
  obtain ⟨hM,hbound⟩ := power hC hT hσ hsmall hr hr1
  obtain ⟨hvar,hzero⟩ := h _ b hM v hv he ht
  exact ⟨fun x hx => (hvar x hx).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)),
    hzero.trans hbound⟩

end PDEWeak.LLZAssembly
