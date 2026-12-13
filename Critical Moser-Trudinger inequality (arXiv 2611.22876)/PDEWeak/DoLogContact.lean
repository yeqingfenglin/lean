import PDEWeak.DoEstimates
import PDEWeak.DoContact

/-! # The log determinant at a parabolic two-point contact -/
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff NNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsLocallyBoundedPshOn)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {U : ℝ → ComplexModel n → ℝ} {b a M m A L t D : ℝ}
  {x y : ComplexModel n}

/-- The time-only coefficient cancels between the two points. This uses
no differentiated parabolic equation and is valid at the upper time end. -/
theorem do_log_contact (hf : DoFlow b U) (h : DoControl U a M m A)
    (hb : 0 < b) (ha : 0 < a) (hM : 0 < M)
    (ht : t ∈ Ioc a (1/2:ℝ)) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (hD : 0 < D) (he : U t y-U t x = D*(M^2+2-‖x‖^2-(U t x)^2))
    (hc : ∀ᶠ s in 𝓝[<] t, (s-a)^n*(U s y-U s x) ≤
      ((t-a)^n*D)*(M^2+2-‖x‖^2-(U s x)^2)) :
    -(D*(2*M^2+(n:ℝ)*(M^2+2)/(t-a))) ≤
      Real.log (complexHessian (U t) y).det.re - Real.log (complexHessian (U t) x).det.re := by
  have ht' : t ∈ Ioc 0 (1/2:ℝ) := ⟨ha.trans ht.1,ht.2⟩
  have ht'' : t ∈ Icc a (1/2:ℝ) := ⟨ht.1.le,ht.2⟩
  obtain ⟨_,p,hp,hX⟩ := hf.equation t ht' x hx
  obtain ⟨_,q,hq,hY⟩ := hf.equation t ht' y hy
  have hpos := mul_pos (pow_pos (by linarith [ht.2] : 0 < 1-t) n) hb
  rw [hY,hX,Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_mul hpos.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,add_sub_add_left_eq_sub]
  have htime := do_time_contact (n := n) (K := M^2+2-‖x‖^2) ht.1 hp hq he hc
  have h₁ : U t x * p ≤ M^2 := by
    have hpt := h.time t ht'' x hx
    rw [hp.deriv] at hpt
    exact (le_abs_self _).trans (by
      rw [abs_mul,sq]
      exact mul_le_mul (h.amplitude t ht'' x (ball_subset_closedBall hx)) hpt
        (abs_nonneg _) hM.le)
  have h₂ : (n:ℝ)*(M^2+2-‖x‖^2-(U t x)^2)/(t-a) ≤ (n:ℝ)*(M^2+2)/(t-a) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖,sq_nonneg (U t x)]) (Nat.cast_nonneg n))
      (sub_nonneg.mpr ht.1.le)
  apply le_trans _ htime
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith only [h₁,h₂]

end PDEWeak
