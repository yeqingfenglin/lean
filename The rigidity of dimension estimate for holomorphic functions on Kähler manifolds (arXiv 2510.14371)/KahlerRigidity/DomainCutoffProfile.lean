import KahlerRigidity.DivisionTransition

/-!
# Smooth cutoffs on a positive half-line

Multiplication of the derivative by the argument makes its bound
uniform down to zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Real
open scoped Topology ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

def logCutoff (a t : ℝ) : ℝ := if 0 < t then smoothTransition (2 + a * log t) else 0

theorem logCutoff_zero {a t : ℝ} (ha : 0 < a) (ht : t ≤ exp (-2/a)) :
    logCutoff a t = 0 := by
  unfold logCutoff
  split
  next hp =>
    apply smoothTransition.zero_of_nonpos
    have h := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mpr ht) ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h
    linarith
  next => rfl

theorem logCutoff_eq {a t : ℝ} (ht : 0 < t) :
    logCutoff a =ᶠ[𝓝 t] smoothTransition ∘ fun u => 2 + a * log u := by
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [logCutoff,if_pos (show 0 < u from hu),Function.comp_apply]

theorem smooth_logCutoff {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (logCutoff a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · apply ContDiffAt.congr_of_eventuallyEq _ (logCutoff_eq ht)
    exact smoothTransition.contDiff.contDiffAt.comp t
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_log.mpr ht.ne')))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((le_of_not_gt ht).trans_lt (exp_pos (-2/a)))] with u hu
    exact logCutoff_zero ha (show u < _ from hu).le

theorem deriv_logCutoff {C t : ℝ} (hC : ∀ t : ℝ, deriv smoothTransition t ≤ C)
    {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |deriv (logCutoff a) t * t| ≤ C * a := by
  have h₁ := ((Real.hasDerivAt_log ht.ne').const_mul a).const_add 2
  have h₂ := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2+a*log t)).hasDerivAt.comp t h₁
  rw [(logCutoff_eq ht).deriv_eq, h₂.deriv, mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne',mul_one]
  have hpos : 0 ≤ deriv smoothTransition (2+a*log t) := smoothTransition.monotone.deriv_nonneg
  rw [abs_of_nonneg (mul_nonneg hpos ha.le)]
  exact mul_le_mul_of_nonneg_right (hC _) ha.le

theorem logCutoff_one {a t : ℝ} (ht : 0 < t) (h : -1 ≤ a * log t) :
    logCutoff a t = 1 := by
  rw [logCutoff,if_pos ht]
  exact smoothTransition.one_of_one_le (by linarith)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
