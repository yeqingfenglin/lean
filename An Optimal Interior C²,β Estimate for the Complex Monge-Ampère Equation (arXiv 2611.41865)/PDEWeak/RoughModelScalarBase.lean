import PDEWeak.RoughModelDef

/-!
# The logarithmic profile at and away from zero

At zero we use both sides of the limit of the real logarithm.
Derivatives are computed on a slightly larger open interval so that
the formulas are also valid at the endpoint of the model range.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace PDEWeak.RoughModel

variable {r : ℝ}

private theorem q_germ (hr : 0 < r) :
    q =ᶠ[𝓝 r] fun x => (8 - Real.log x)⁻¹ := by
  filter_upwards [eventually_ne_nhds hr.ne'] with x hx
  exact if_neg hx

theorem q_smooth (hr : 0 < r) (hr' : r ≤ 5) : ContDiffAt ℝ ∞ q r := by
  have hne : 8 - Real.log r ≠ 0 := by linarith [Real.log_le_sub_one_of_pos hr]
  exact ((contDiffAt_const.sub (Real.contDiffAt_log.mpr hr.ne')).inv hne).congr_of_eventuallyEq
    (q_germ hr)

theorem q_cont (hr : 0 ≤ r) (hr' : r ≤ 5) : ContinuousAt q r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [continuousAt_iff_punctured_nhds, q_zero]
    have ht : Tendsto (fun t => 8 - Real.log t) (𝓝[≠] 0) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [Real.tendsto_log_nhdsNE_zero.eventually (eventually_le_atBot (8-b))]
        with t ht
      linarith
    apply (tendsto_inv_atTop_zero.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_neg (show t ≠ 0 from ht)).symm
  exact (q_smooth h hr').continuousAt

theorem q_hasDeriv (hr : 0 < r) (hr' : r < 6) : HasDerivAt q (q r^2 / r) r := by
  have hne : 8 - Real.log r ≠ 0 := by linarith [Real.log_le_sub_one_of_pos hr]
  have h := ((Real.hasDerivAt_log hr.ne').const_sub 8).inv hne
  have h' : HasDerivAt q (-(-r⁻¹)/(8 - Real.log r)^2) r :=
    h.congr_of_eventuallyEq (q_germ hr)
  convert h' using 1
  rw [(q_germ hr).eq_of_nhds, inv_pow]
  ring

theorem profile_smooth (hr : 0 < r) (hr' : r ≤ 5) : ContDiffAt ℝ ∞ profile r :=
  contDiffAt_id.mul (q_smooth hr hr')

private theorem profile_deriv_open (hr : 0 < r) (hr' : r < 6) :
    deriv profile r = q r + q r^2 := by
  have h := ((hasDerivAt_id' r).mul (q_hasDeriv hr hr')).deriv
  rw [one_mul,mul_div_cancel₀ _ hr.ne'] at h
  exact h

theorem profile_deriv (hr : 0 < r) (hr' : r ≤ 5) :
    deriv profile r = q r + q r^2 :=
  profile_deriv_open hr (by linarith)

theorem profile_second (hr : 0 < r) (hr' : r ≤ 5) :
    deriv (deriv profile) r = (q r^2 + 2*q r^3) / r := by
  have h6 : r < 6 := by linarith
  have he : deriv profile =ᶠ[𝓝 r] fun t => q t + q t^2 := by
    filter_upwards [lt_mem_nhds hr, gt_mem_nhds h6] with t ht ht'
    exact profile_deriv_open ht ht'
  have hd := q_hasDeriv hr h6
  rw [he.deriv_eq, (hd.fun_add (hd.fun_pow 2)).deriv]
  norm_num
  ring

end PDEWeak.RoughModel
