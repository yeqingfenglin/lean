import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Radial cutoff and its primitive

The primitive appears in the Dirichlet integral. Its derivative is
the negative of the weight in the height integral.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

def weight (z : ℝ) : ℝ := Real.smoothTransition (2-z)

def kernel (z : ℝ) : ℝ := ∫ s in z..2, weight s

theorem weight_smooth : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem weight_bound (z : ℝ) : weight z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem weight_one {z : ℝ} (hz : z ≤ 1) : weight z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem weight_zero {z : ℝ} (hz : 2 ≤ z) : weight z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem kernel_zero {z : ℝ} (hz : 2 ≤ z) : kernel z = 0 := by
  unfold kernel
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  rw [uIcc_of_ge hz]
  exact fun _ h => weight_zero h.1

theorem kernel_hasDeriv (z : ℝ) : HasDerivAt kernel (-weight z) z :=
  intervalIntegral.integral_hasDerivAt_left (weight_smooth.continuous.intervalIntegrable z 2)
    (weight_smooth.continuous.stronglyMeasurableAtFilter _ _) weight_smooth.continuous.continuousAt

theorem kernel_deriv : deriv kernel = fun z => -weight z :=
  funext fun z => (kernel_hasDeriv z).deriv

theorem kernel_smooth : ContDiff ℝ ∞ kernel := by
  rw [contDiff_infty_iff_deriv,kernel_deriv]
  exact ⟨fun z => (kernel_hasDeriv z).differentiableAt,weight_smooth.neg⟩

theorem profile_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, -1 ≤ z → |deriv weight z| ≤ C ∧ |kernel z| ≤ C := by
  have h := ((contDiff_infty_iff_deriv.mp weight_smooth).2.continuous.abs).add
    kernel_smooth.continuous.abs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun z hz => ?_⟩
  by_cases hh : z ≤ 2
  · have h' := (le_abs_self _).trans ((hC z ⟨hz,hh⟩).trans (le_max_right (1:ℝ) C))
    change |deriv weight z| + |kernel z| ≤ max 1 C at h'
    constructor <;> linarith [abs_nonneg (deriv weight z), abs_nonneg (kernel z)]
  · have he : weight =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds (lt_of_not_ge hh)] with w hw using weight_zero hw.le
    rw [he.deriv_eq,deriv_const',kernel_zero (lt_of_not_ge hh).le]
    simp only [abs_zero]
    exact ⟨by positivity,by positivity⟩

end CheegerColding.RadialFrequency
