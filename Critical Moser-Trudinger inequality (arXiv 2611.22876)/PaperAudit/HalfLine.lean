import Profile
import KEBall.SphereMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Logarithmic coordinates on a radius of the unit disc. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open KEBall MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace PaperAudit

private def radius (t : ℝ) := Real.exp (-(t/2))

private lemma radius_deriv (t : ℝ) : HasDerivAt radius (-(radius t / 2)) t := by
  have h := (((hasDerivAt_id' t).div_const 2).neg).exp
  rw [show -(radius t / 2) = radius t * -(1/2) by ring]
  exact h

private theorem ray_limit {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun L : ℝ => ∫ t in (0:ℝ)..L, Real.exp (-t) * g (radius t)) atTop
      (𝓝 (∫ r in (0:ℝ)..1, 2*r*g r)) := by
  have hρ : Tendsto radius atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hc : Continuous (fun r : ℝ => 2*r*g r) := by fun_prop
  have hf := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable (μ := volume) 0 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hf.continuousAt.tendsto.comp hρ).congr' (Eventually.of_forall fun L => ?_)
  have hρc : Continuous radius := continuous_iff_continuousAt.mpr fun t =>
    (radius_deriv t).continuousAt
  have he := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := L)
    (fun t _ => radius_deriv t) (hρc.div_const 2).neg.continuousOn hc
  rw [show radius 0 = 1 by simp [radius]] at he
  change (∫ r in radius L..1, 2*r*g r) = _
  rw [intervalIntegral.integral_symm, ← he, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  have hsq : Real.exp (-t) = (radius t)^2 := by
    rw [sq,radius,← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply,hsq]
  ring

theorem ray_log {w : E 1 → ℝ} (hw : ContDiff ℝ 1 w) {θ : E 1}
    (hθ : θ ∈ unitSphere 1) (hz : w θ = 0) :
    (∫ r in (0:ℝ)..1, 2*r*Real.exp (w (r • θ))) ≤
      Real.exp (1 + (∫ r in (0:ℝ)..1, 2*r*‖fderiv ℝ w (r • θ)‖^2)/16) := by
  let u := fun t => w (radius t • θ)
  let q := fun r : ℝ => fderiv ℝ w (r • θ)
  let d := fun t => q (radius t) ((-(radius t / 2)) • θ)
  have hr : Continuous radius := continuous_iff_continuousAt.mpr fun t =>
    (radius_deriv t).continuousAt
  have hq : Continuous q :=
    (hw.continuous_fderiv one_ne_zero).comp (continuous_id'.smul continuous_const)
  have hd : Continuous d := (hq.comp hr).clm_apply ((hr.div_const 2).neg.smul continuous_const)
  have hu : Continuous u := hw.continuous.comp (hr.smul continuous_const)
  have hu0 : u 0 = 0 := by simp [u,radius,hz]
  have hdu (t : ℝ) : HasDerivAt u (d t) t :=
    ((hw.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      ((radius_deriv t).smul_const θ)
  have h1 : Continuous (fun r : ℝ => Real.exp (w (r • θ))) := by
    exact (hw.continuous.comp (continuous_id'.smul continuous_const)).rexp
  have h2 := hq.norm.pow 2
  refine le_of_tendsto_of_tendsto (ray_limit h1)
    ((tendsto_const_nhds.add ((ray_limit h2).div_const 16)).rexp) ?_
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with L hL
  have hp (t : ℝ) : Real.exp (-t) * Real.exp (w (radius t • θ)) = Real.exp (u t - t) := by
    rw [← Real.exp_add, add_comm,sub_eq_add_neg]
  simp_rw [hp]
  have hi : 0 < ∫ t in (0:ℝ)..L, Real.exp (u t - t) :=
    intervalIntegral.integral_pos hL (hu.sub continuous_id').rexp.continuousOn
      (fun t _ => (Real.exp_pos _).le) ⟨0,⟨le_rfl,le_of_lt hL⟩,Real.exp_pos _⟩
  apply (Real.log_le_iff_le_exp hi).mp
  refine (log_profile_interval hL hu hd hu0 (fun t _ => hdu t)).trans ?_
  have hb : (∫ t in (0:ℝ)..L, d t ^ 2) ≤
      (∫ t in (0:ℝ)..L, Real.exp (-t) * ‖q (radius t)‖^2) / 4 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on (le_of_lt hL) ((hd.pow 2).intervalIntegrable _ _)
      (((continuous_id'.neg.rexp.mul (h2.comp hr)).div_const 4).intervalIntegrable _ _)
    intro t _
    have hn : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have hh : ‖d t‖ ≤ ‖q (radius t)‖ * ‖(-(radius t/2)) • θ‖ :=
      (q (radius t)).le_opNorm _
    have hh' : 0 < radius t := Real.exp_pos _
    have heq : ‖(-(radius t/2)) • θ‖ = radius t / 2 := by
      rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (half_pos hh')]
    rw [heq] at hh
    change (d t)^2 ≤ Real.exp (-t) * ‖q (radius t)‖^2 / 4
    have hsq : Real.exp (-t) = (radius t)^2 := by
      rw [sq,radius,← Real.exp_add]
      congr 1
      ring
    rw [hsq]
    have he := pow_le_pow_left₀ (norm_nonneg (d t)) hh 2
    rw [Real.norm_eq_abs,sq_abs] at he
    linarith
  change 1 + _ ≤ 1 + (∫ t in (0:ℝ)..L, Real.exp (-t) * ‖q (radius t)‖^2) / 16
  linarith

end PaperAudit

#print axioms PaperAudit.ray_log
