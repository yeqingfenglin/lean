import PDEWeak.DoGradient
import PDEWeak.DoProfile
import PDEWeak.MeanField

/-!
# Real coordinates for the positive-time approximating slices

At time one quarter the shrinking profile has factor three quarters.
Rescale each approximation by its reciprocal and pull back by the
real-linear isometry of the two ball models.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Metric Set
open scoped ContDiff NNReal Topology
open KEBall KEBall.BedfordTaylor
open PshLines.FirstPass (ComplexModel)

noncomputable section
namespace PDEWeak

variable {n : ℕ}

/-- The rescaled quarter-time slice in the real model. -/
def doRealSlice (U : ℝ → ComplexModel n → ℝ) (x : E n) : ℝ :=
  (4/3 : ℝ) * U (1/4) (complexCoordinates n x)

private theorem real_slice_mem {x : E n} (hx : x ∈ closedUnitBall n) :
    complexCoordinates n x ∈ closedBall (0 : ComplexModel n) 1 :=
  mem_closedBall_zero_iff.mpr
    (((complexCoordinates n).norm_map x).trans_le (mem_closedBall_zero_iff.mp hx))

private theorem real_slice_dist (r s : ℝ) :
    dist ((4/3 : ℝ)*r) ((4/3 : ℝ)*s) ≤ 2 * dist r s := by
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4/3)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- The gradient bound extends continuously from the interior to the
sphere, where it concerns the derivative within the closed ball. -/
theorem do_real_slice_bounds {U : ℝ → ComplexModel n → ℝ} {G : ℝ≥0} {b : ℝ}
    (h : DoFlow b U) (hl : LipschitzOnWith G (U (1/4)) (closedBall (0 : ComplexModel n) 1)) :
    ContDiffOn ℝ ∞ (doRealSlice U) (closedUnitBall n) ∧
      ∀ x ∈ closedUnitBall n, ‖fderivWithin ℝ (doRealSlice U) (closedUnitBall n) x‖ ≤ (2:ℝ) * G := by
  have ht : (1/4:ℝ) ∈ Ioc 0 (1/2 : ℝ) := by norm_num
  have hs : ContDiffOn ℝ ∞ (doRealSlice U) (closedUnitBall n) :=
    contDiffOn_const.mul ((h.smooth _ ht).comp
      (complexCoordinates n).toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hx => real_slice_mem hx))
  have hg : LipschitzOnWith (2*G) (doRealSlice U) (closedUnitBall n) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hxy := hl.dist_le_mul _ (real_slice_mem hx) _ (real_slice_mem hy)
    rw [(complexCoordinates n).isometry.dist_eq] at hxy
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
    exact (real_slice_dist _ _).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hu : UniqueDiffOn ℝ (closedUnitBall n) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E n) 1)
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem (mem_ball_self one_pos))⟩
  have hc := (hs.continuousOn_fderivWithin hu (by simp)).norm
  have hcl : closure (unitBall n) = closedUnitBall n := closure_ball _ one_ne_zero
  refine ⟨hs,fun x hx => ?_⟩
  apply le_on_closure (s := unitBall n)
    (f := fun y => ‖fderivWithin ℝ (doRealSlice U) (closedUnitBall n) y‖)
    (g := fun _ => (2:ℝ) * G) _ (by rw [hcl]; exact hc) continuousOn_const (by rw [hcl]; exact hx)
  intro y hy
  have hy' : closedUnitBall n ∈ 𝓝 y := closedBall_mem_nhds_of_mem hy
  rw [fderivWithin_of_mem_nhds hy']
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitzOn ℝ hy' hg

/-- Identifying the limiting profile gives uniform convergence of the
rescaled smooth real slices, with the same boundary values in the limit. -/
theorem DoApproximation.real_slice {v : ComplexModel n → ℝ}
    {U : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ} {b : ℝ}
    (h : DoApproximation b v U V)
    (he : EqOn (V (1/4)) (fun x => (1-(1/4 : ℝ))*v x) (closedBall (0 : ComplexModel n) 1)) :
    TendstoUniformlyOn (fun j => doRealSlice (U j)) (v ∘ complexCoordinates n) atTop
      (closedUnitBall n) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform _ (half_pos hε)] with j hj
  intro x hx
  have hx' := real_slice_mem hx
  have hlim : dist (V (1/4) (complexCoordinates n x)) (U j (1/4) (complexCoordinates n x)) < ε/2 :=
    hj (1/4,complexCoordinates n x) ⟨by norm_num,hx'⟩
  have hval : (v ∘ complexCoordinates n) x = (4/3 : ℝ) * V (1/4) (complexCoordinates n x) := by
    rw [Function.comp_apply, he hx']
    ring
  rw [hval]
  exact (real_slice_dist _ _).trans_lt (by linarith only [hlim])

end PDEWeak
