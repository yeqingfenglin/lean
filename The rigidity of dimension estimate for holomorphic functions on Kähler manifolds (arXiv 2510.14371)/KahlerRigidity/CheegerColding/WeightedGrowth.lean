import KahlerRigidity.Manifold
import KahlerRigidity.Normalized
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian-weighted peaks of growth functions

The three-circle theorem bounds the function outside a prescribed ball
by the polynomial extrapolation of its maximum on that ball. For a
sufficiently large Gaussian weight the extrapolation cannot increase
the weighted maximum.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Metric
open scoped Manifold

private theorem gaussian_tail {d : ℕ} {R τ u : ℝ} (hu : 1 ≤ u)
    (hsize : 2 * (d : ℝ) ≤ τ * R^2) :
    (u^d)^2 * Real.exp (-τ * (R*u)^2) ≤ Real.exp (-τ * R^2) := by
  have hu' := zero_lt_one.trans_le hu
  have hlog : Real.log u ≤ u^2 - 1 :=
    (Real.log_le_sub_one_of_pos hu').trans (by nlinarith)
  have hmul := mul_le_mul hsize hlog (Real.log_nonneg hu)
    ((by positivity : 0 ≤ 2 * (d : ℝ)).trans hsize)
  have hp : u^d = Real.exp ((d : ℝ) * Real.log u) := by
    rw [Real.exp_nat_mul, Real.exp_log hu']
  rw [hp, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hmul]

variable {n : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  [ChartedSpace (Fin n → ℂ) X]

/-- A nonzero growth function has a nonzero global weighted maximum
in the designated closed ball. -/
theorem weighted_peak {p : X} {d : ℕ} {f : X → ℂ} {R τ : ℝ}
    (ht : ThreeCircle p (holomorphicAlgebra n)) (hf : f ∈ O n p d)
    (hne : f ≠ 0) (hR : 0 < R) (hτ : 0 < τ) (hsize : 2 * (d : ℝ) ≤ τ * R^2) :
    ∃ x ∈ closedBall p R, f x ≠ 0 ∧ ∀ z : X,
      ‖f z‖^2 * Real.exp (-τ * dist p z ^ 2) ≤ ‖f x‖^2 * Real.exp (-τ * dist p x ^ 2) := by
  have hf' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f := hf.1
  have hc := hf'.continuous
  obtain ⟨w, hw, hw'⟩ := ht.detects hR hf hne
  have hw₀ : w ∈ closedBall p R := mem_closedBall.mpr ((dist_comm _ _).trans_le hw)
  have hK := isCompact_closedBall p R
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨w,hw₀⟩ hc.norm.continuousOn
  have hy' : 0 < ‖f y‖ := (norm_pos_iff.mpr hw').trans_le (hmax hw₀)
  let W := fun z => ‖f z‖^2 * Real.exp (-τ * dist p z ^ 2)
  have hW : Continuous W := by unfold W; fun_prop
  obtain ⟨x, hx, hpeak⟩ := hK.exists_isMaxOn ⟨y,hy⟩ hW.continuousOn
  have hx' : 0 < W x := (show 0 < W y by unfold W; positivity).trans_le (hpeak hy)
  refine ⟨x, hx, fun h => hx'.ne' (by simp [W, h]), fun z => ?_⟩
  by_cases hz : dist p z ≤ R
  · exact hpeak (mem_closedBall.mpr ((dist_comm _ _).trans_le hz))
  let u := dist p z / R
  have hu : 1 ≤ u := (one_le_div hR).mpr (le_of_not_ge hz)
  have he : dist p z = R * u := (mul_div_cancel₀ _ hR.ne').symm
  have hb : ‖f z‖ ≤ ‖f y‖ * u^d := ht.rescale hf hR hy'
    (fun v hv => hmax (mem_closedBall.mpr ((dist_comm _ _).trans_le hv))) hu he.le
  have hdist : dist p y ≤ R := (dist_comm _ _).trans_le (mem_closedBall.mp hy)
  calc
    _ ≤ (‖f y‖ * u^d)^2 * Real.exp (-τ * (R*u)^2) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _)
        (Real.exp_pos _).le
    _ ≤ ‖f y‖^2 * Real.exp (-τ * R^2) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (gaussian_tail hu hsize) (sq_nonneg _)
    _ ≤ W y := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ dist_nonneg hdist _) (neg_nonpos.mpr hτ.le)))
      (sq_nonneg _)
    _ ≤ W x := hpeak hy

end KahlerRigidity.CheegerColding
