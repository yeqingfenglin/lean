import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A regularized positive part with derivative in the unit interval.
It vanishes on a neighborhood of zero and differs from the positive part
by at most the width of the transition. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff Interval

noncomputable section
namespace PaperAudit.Polar

def slope (ε x : ℝ) : ℝ := Real.smoothTransition (2 * x / ε - 1)

def cut (ε x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, slope ε s

variable {ε x : ℝ}

theorem slope_cont (ε : ℝ) : Continuous (slope ε) :=
  Real.smoothTransition.continuous.comp
    (((continuous_const.mul continuous_id).div_const ε).sub continuous_const)

theorem slope_bounds (ε x : ℝ) : 0 ≤ slope ε x ∧ slope ε x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cut_deriv (ε x : ℝ) : HasDerivAt (cut ε) (slope ε x) x :=
  intervalIntegral.integral_hasDerivAt_right ((slope_cont ε).intervalIntegrable _ _)
    ((slope_cont ε).stronglyMeasurableAtFilter _ _) (slope_cont ε).continuousAt

theorem cut_smooth (ε : ℝ) : ContDiff ℝ 1 (cut ε) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (cut_deriv ε x).differentiableAt, ?_⟩
  rw [show deriv (cut ε) = slope ε from funext fun x => (cut_deriv ε x).deriv]
  exact slope_cont ε

theorem cut_zero (hε : 0 < ε) (hx : x ≤ ε / 2) : cut ε x = 0 := by
  have he : EqOn (slope ε) (fun _ => (0 : ℝ)) (uIcc 0 x) := by
    intro y hy
    have h : y ≤ ε / 2 := hy.2.trans (max_le (by positivity) hx)
    apply Real.smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr ((div_le_iff₀ hε).mpr (by linarith))
  simpa [cut] using intervalIntegral.integral_congr (μ := volume) he

theorem cut_bounds (hε : 0 < ε) (x : ℝ) :
    0 ≤ cut ε x ∧ cut ε x ≤ max x 0 ∧ max x 0 ≤ cut ε x + ε := by
  rcases le_total x 0 with h | h
  · rw [cut_zero hε (h.trans (by positivity)), max_eq_right h]
    simp [hε.le]
  rw [max_eq_left h]
  have hp : 0 ≤ cut ε x := intervalIntegral.integral_nonneg_of_forall h
    (fun s => (slope_bounds ε s).1)
  refine ⟨hp, ?_, ?_⟩
  · have hm := intervalIntegral.integral_mono_on h
      ((slope_cont ε).intervalIntegrable (0 : ℝ) x (μ := volume))
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable _ _)
      (fun y _ => (slope_bounds ε y).2)
    simpa [cut] using hm
  · rcases le_total x ε with hx | hx
    · linarith
    have he : EqOn (slope ε) (fun _ => (1 : ℝ)) (uIcc ε x) := by
      rw [uIcc_of_le hx]
      intro y hy
      apply Real.smoothTransition.one_of_one_le
      rw [le_sub_iff_add_le, le_div_iff₀ hε]
      linarith [hy.1]
    have hv : (∫ s in ε..x, slope ε s) = x - ε := by
      rw [intervalIntegral.integral_congr he]
      simp
    have hp' : 0 ≤ cut ε ε := intervalIntegral.integral_nonneg_of_forall hε.le
      (fun s => (slope_bounds ε s).1)
    have hi : cut ε ε + (∫ s in ε..x, slope ε s) = cut ε x :=
      intervalIntegral.integral_add_adjacent_intervals ((slope_cont ε).intervalIntegrable _ _)
        ((slope_cont ε).intervalIntegrable _ _)
    linarith

end PaperAudit.Polar
