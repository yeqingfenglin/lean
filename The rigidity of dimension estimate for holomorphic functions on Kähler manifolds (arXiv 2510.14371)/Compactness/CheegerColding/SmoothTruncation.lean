import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# A smooth truncation for zero-boundary data

Integrating the smooth transition gives a truncation with derivative
in the unit interval. It vanishes on a neighborhood of zero and agrees
with the identity up to a constant on the retained range.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open scoped ContDiff

variable {a t : ℝ}

def truncationSlope (a t : ℝ) := Real.smoothTransition ((t-a)/a)

def smoothTruncation (a t : ℝ) := ∫ r in a..t, truncationSlope a r

theorem smooth_truncationSlope (a : ℝ) : ContDiff ℝ ∞ (truncationSlope a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)

theorem slope_of_truncation (a t : ℝ) :
    HasDerivAt (smoothTruncation a) (truncationSlope a t) t := by
  have hc := (smooth_truncationSlope a).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_smoothTruncation (a : ℝ) : deriv (smoothTruncation a) = truncationSlope a :=
  funext fun t => (slope_of_truncation a t).deriv

theorem smoothTruncation_smooth (a : ℝ) : ContDiff ℝ ∞ (smoothTruncation a) := by
  rw [contDiff_infty_iff_deriv,deriv_smoothTruncation]
  exact ⟨fun t => (slope_of_truncation a t).differentiableAt,smooth_truncationSlope a⟩

theorem truncationSlope_range (a t : ℝ) : truncationSlope a t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem truncationSlope_one (ha : 0 < a) (ht : 2*a ≤ t) : truncationSlope a t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith))

theorem smoothTruncation_zero (ha : 0 < a) (ht : t ≤ a) : smoothTruncation a t = 0 := by
  have he : EqOn (truncationSlope a) (fun _ => (0:ℝ)) (uIcc a t) := by
    rw [uIcc_of_ge ht]
    exact fun _ hr => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) ha.le)
  rw [smoothTruncation,intervalIntegral.integral_congr he]
  simp

theorem smoothTruncation_nonneg (ha : 0 < a) (t : ℝ) : 0 ≤ smoothTruncation a t := by
  rcases le_total t a with ht|ht
  · exact (smoothTruncation_zero ha ht).ge
  exact intervalIntegral.integral_nonneg_of_forall ht (fun _ => (truncationSlope_range _ _).1)

theorem smoothTruncation_le (ha : 0 < a) (ht : 0 ≤ t) : smoothTruncation a t ≤ t := by
  rcases le_total t a with h|h
  · rwa [smoothTruncation_zero ha h]
  apply (intervalIntegral.integral_mono_on h
    ((smooth_truncationSlope a).continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => (truncationSlope_range _ _).2)).trans
  simpa using sub_le_self t ha.le

theorem smoothTruncation_eq (ha : 0 < a) (ht : 2*a ≤ t) :
    smoothTruncation a t = smoothTruncation a (2*a) + (t-2*a) := by
  have hi := (smooth_truncationSlope a).continuous
  have he : EqOn (truncationSlope a) (fun _ => (1:ℝ)) (uIcc (2*a) t) := by
    rw [uIcc_of_le ht]
    exact fun _ hr => truncationSlope_one ha hr.1
  rw [smoothTruncation,← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable a (2*a)) (hi.intervalIntegrable _ t),intervalIntegral.integral_congr he]
  simp [smoothTruncation]

theorem smoothTruncation_lower (ha : 0 < a) (t : ℝ) : t-2*a ≤ smoothTruncation a t := by
  rcases le_total t (2*a) with h|h
  · exact (sub_nonpos.mpr h).trans (smoothTruncation_nonneg ha t)
  rw [smoothTruncation_eq ha h]
  exact le_add_of_nonneg_left (smoothTruncation_nonneg ha _)

end CheegerColding
