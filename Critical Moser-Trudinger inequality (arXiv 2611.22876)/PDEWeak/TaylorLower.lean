import PDEWeak.TestAlgebra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth lower test functions from a second-order expansion

The quadratic Taylor polynomial has the prescribed value and complex Hessian.
Differentiability of the gradient controls its first-order remainder.
The mean value inequality then bounds the error in the function itself.
-/

set_option autoImplicit false
open Filter Metric Set PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open scoped ContDiff Topology

namespace PDEWeak

private theorem quadratic_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 ψ x) :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ q x = ψ x ∧
      fderiv ℝ q = fun y => fderiv ℝ ψ x + fderiv ℝ (fderiv ℝ ψ) x (y - x) := by
  let A := fderiv ℝ ψ x
  let B := fderiv ℝ (fderiv ℝ ψ) x
  let q (y : E) := ψ x + A (y - x) + (2 : ℝ)⁻¹ • B (y - x) (y - x)
  have hs (v w : E) : B v w = B w v := h.isSymmSndFDerivAt (by simp) v w
  have hd : ContDiff ℝ ∞ (fun y : E => y - x) := contDiff_id.sub contDiff_const
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.add (A.contDiff.comp hd)).add
      (((B.contDiff.comp hd).clm_apply hd).const_smul _)
  refine ⟨q, hq, by simp [q], ?_⟩
  funext y
  have hp : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have ha := (A.hasFDerivAt.comp y hp).const_add (ψ x)
  have hb := ((B.hasFDerivAt.comp y hp).clm_apply hp).const_smul (2 : ℝ)⁻¹
  rw [show fderiv ℝ q y = _ from (ha.add hb).fderiv]
  ext v
  change A v + (2 : ℝ)⁻¹ * (B (y - x) v + B v (y - x)) = A v + B (y - x) v
  rw [hs v]
  ring

/-- A single smooth test preserves the complex Hessian and lies below the
given function near the point after every positive quadratic penalty. -/
theorem taylor_lower {n : ℕ} {ψ : ComplexModel n → ℝ} {x : ComplexModel n}
    (h : ContDiffAt ℝ 2 ψ x) :
    ∃ q : ComplexModel n → ℝ, ContDiff ℝ ∞ q ∧ q x = ψ x ∧
      complexHessian q x = complexHessian ψ x ∧
      ∀ b : ℝ, 0 < b → ∀ᶠ y in 𝓝 x, q y - b * dist y x ^ 2 ≤ ψ y := by
  obtain ⟨q, hq, hqx, hd⟩ := quadratic_jet h
  have h₂ : fderiv ℝ (fderiv ℝ q) x = fderiv ℝ (fderiv ℝ ψ) x := by
    rw [hd]
    exact (((fderiv ℝ (fderiv ℝ ψ) x).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add (fderiv ℝ ψ x)).fderiv
  refine ⟨q, hq, hqx, ?_, ?_⟩
  · ext i j
    simp only [complexHessian, realHessian_eq_fderiv, h₂]
  intro b hb
  have hD := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hloc : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (q - ψ) z ∧
      ‖fderiv ℝ (q - ψ) z‖ ≤ b * ‖z - x‖ := by
    filter_upwards [hD.hasFDerivAt.isLittleO.bound hb,
      h.eventually (by norm_num)] with z hz hz'
    have hdq := hq.differentiable (by simp) z
    have hdψ := hz'.differentiableAt (by norm_num)
    refine ⟨hdq.sub hdψ, ?_⟩
    rw [fderiv_sub hdq hdψ, hd, norm_sub_rev, ← sub_sub]
    exact hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hloc
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hsub : closedBall x (dist y x) ⊆ ball x r := closedBall_subset_ball (mem_ball.mp hy)
  have hbound := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := q - ψ) (C := b * dist y x)
    (fun z hz => (hball z (hsub hz)).1)
    (fun z hz => (hball z (hsub hz)).2.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz) hb.le))
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rw [Pi.sub_apply, Pi.sub_apply, hqx, sub_self, sub_zero, Real.norm_eq_abs,
    ← dist_eq_norm, mul_assoc, ← sq] at hbound
  linarith [(le_abs_self _).trans hbound]

end PDEWeak
