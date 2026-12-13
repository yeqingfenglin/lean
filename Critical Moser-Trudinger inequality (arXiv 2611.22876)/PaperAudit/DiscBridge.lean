import DirichletApprox
import DirichletEnergy
import LogReduction

/-! Transfer the real-plane bound to the logarithmic inequality in all
positive complex dimensions, preserving the sharp additive constant. -/

set_option autoImplicit false
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger CriticalMT
open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace PaperAudit

private theorem disc_test_integrable {f : E 1 → ℝ}
    (h : ContinuousOn f (closedUnitBall 1)) :
    IntegrableOn f (unitBall 1) (volume0 1) :=
  h.integrableOn_of_subset_isCompact (isCompact_closedBall _ _) measurableSet_ball
    ball_subset_closedBall (by rw [volume0_unitBall 1 (by decide)]; exact ENNReal.one_ne_top)

/-- The test functions have ordinary Euclidean Dirichlet integral at most B.
The integral on the left is a probability average. -/
theorem fullLog_of_good (h : ∀ {L B : ℝ} {w : E 1 → ℝ}, GoodTest L B w →
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) ≤ Real.exp (1 + B / (16 * Real.pi))) :
    FullLog := by
  apply fullLog_iff.mpr
  intro u W hW hs hp hz
  let v := u ∘ complexCoordinates 1
  have hu := smooth_memE0 (R := 1) Subset.rfl hW hs hp hz
  obtain ⟨hv,hneg,hzero,hE,hZ⟩ := disc_real_coordinates u W hW hs hp hz
  have hpos : 0 < (meanExp (fun z => (u z : EReal))).toReal := by
    apply ENNReal.toReal_pos _ (disc_log_bound hu.isE1).1.ne
    rw [meanExp_eq]
    exact (zero_lt_one.trans_le
      (exponentialIntegral_ge_one (by decide) hu.isE1 (zero_le_one : (0 : ℝ) ≤ 1))).ne'
  rw [hE]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨L,w,hw,hclose⟩ := good_approx hv hneg hzero he
  apply (Real.log_le_iff_le_exp hpos).mpr
  rw [hZ]
  have hvc : ContinuousOn v (closedUnitBall 1) :=
    fun _ hx => (hv.contDiffAt hx).continuousAt.continuousWithinAt
  have hvi : IntegrableOn (fun x => Real.exp (-v x)) (unitBall 1) (volume0 1) :=
    disc_test_integrable (Real.continuous_exp.comp_continuousOn hvc.neg)
  have hwi : IntegrableOn (fun x => Real.exp (w x)) (unitBall 1) (volume0 1) :=
    disc_test_integrable (Real.continuous_exp.comp hw.smooth.continuous).continuousOn
  let D := ∫ x in unitBall 1, ‖fderiv ℝ v x‖^2 ∂volume0 1
  calc
    _ ≤ ∫ x in unitBall 1, Real.exp (w x) * Real.exp ε ∂volume0 1 := by
      apply setIntegral_mono_on hvi (hwi.mul_const _) measurableSet_ball
      intro x hx
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (hclose x hx)
    _ ≤ Real.exp (1 + Real.pi * D / (16 * Real.pi)) * Real.exp ε := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (h hw) (Real.exp_pos _).le
    _ = Real.exp (D / 16 + 1 + ε) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring

end PaperAudit

#print axioms PaperAudit.fullLog_of_good
