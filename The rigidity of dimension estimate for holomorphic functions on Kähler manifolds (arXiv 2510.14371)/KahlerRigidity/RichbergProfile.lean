import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A smooth convex replacement for the positive part

Integrating a flat increasing function gives a profile that vanishes
exactly on the negative half line. Its supporting lines will preserve
strict plurisubharmonicity in the gluing argument.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Filter
open scoped ContDiff Topology

namespace KahlerRigidity.Richberg

def ramp (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, expNegInvGlue x

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (expNegInvGlue t) t := by
  have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := ⊤)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv, show deriv ramp = expNegInvGlue from
    funext fun t => (ramp_deriv t).deriv]
  exact ⟨fun t => (ramp_deriv t).differentiableAt,expNegInvGlue.contDiff⟩

@[simp] theorem ramp_zero : ramp 0 = 0 := by simp [ramp]

theorem ramp_slope {x y : ℝ} (h : x < y) :
    expNegInvGlue x * (y-x) ≤ ramp y - ramp x ∧
    ramp y - ramp x ≤ expNegInvGlue y * (y-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope ramp expNegInvGlue h
    ramp_smooth.continuous.continuousOn (fun t _ => ramp_deriv t)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (expNegInvGlue.monotone hz.1.le) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (expNegInvGlue.monotone hz.2.le) (sub_nonneg.mpr h.le)⟩

theorem supporting_line (x y : ℝ) :
    expNegInvGlue x * (y-x) ≤ ramp y - ramp x := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact (ramp_slope h).1
  · simp
  · linarith only [(ramp_slope h).2]

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  simpa only [expNegInvGlue.zero,ramp_zero,zero_mul,sub_zero] using supporting_line 0 t

theorem ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  apply le_antisymm _ (ramp_nonneg _)
  have h := supporting_line t 0
  rw [expNegInvGlue.zero_of_nonpos ht,zero_mul,ramp_zero] at h
  linarith

theorem ramp_lt {s t : ℝ} (hs : 0 < s) (h : s < t) : ramp s < ramp t :=
  sub_pos.mp ((mul_pos (expNegInvGlue.pos_of_pos hs) (sub_pos.mpr h)).trans_le
    (supporting_line s t))

theorem ramp_pos {t : ℝ} (ht : 0 < t) : 0 < ramp t :=
  (ramp_nonneg (t/2)).trans_lt (ramp_lt (half_pos ht) (half_lt_self ht))

end KahlerRigidity.Richberg
