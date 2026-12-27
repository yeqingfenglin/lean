import PDEWeak.RoughModelScalarBase

/-!
# Subharmonicity of the logarithmic square root

The derivative of the square root of the cubic is nonnegative and
increasing on the positive axis. For the composition with q, these two
signs give nonnegativity of the radial Laplacian at s = 0 and s = r.
The intermediate values follow by linearity in s.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace PDEWeak.RoughModel

variable {r : ℝ}

theorem rootProfile_smooth (hr : 0 < r) (hr' : r ≤ 5) :
    ContDiffAt ℝ ∞ rootProfile r := by
  have hv : ContDiff ℝ ∞ value := by unfold value; fun_prop
  have hp : 0 < value (q r) := zero_lt_one.trans_le (value_ge (q_pos hr hr').le)
  exact (hv.contDiffAt.comp r (q_smooth hr hr')).sqrt hp.ne'

private def slope (t : ℝ) : ℝ := 1 + 4*t + 6*t^2

private def rootSlope (t : ℝ) : ℝ := slope t / (2 * Real.sqrt (value t))

private theorem value_hasDeriv (t : ℝ) : HasDerivAt value (slope t) t := by
  have ht := hasDerivAt_id' t
  have h := ((ht.const_add 1).fun_add ((ht.fun_pow 2).const_mul 2)).fun_add
    ((ht.fun_pow 3).const_mul 2)
  convert! h using 1
  unfold slope
  norm_num
  ring

private theorem slope_hasDeriv (t : ℝ) : HasDerivAt slope (4 + 12*t) t := by
  have ht := hasDerivAt_id' t
  have h := ((ht.const_mul 4).const_add 1).fun_add ((ht.fun_pow 2).const_mul 6)
  convert! h using 1
  norm_num
  ring

private theorem discriminant {t : ℝ} (ht : 0 < t) :
    0 ≤ 2 * value t * (4+12*t) - slope t ^ 2 := by
  calc
    0 ≤ 7 + 24*t + 12*t^2 + 16*t^3 + 12*t^4 := by positivity
    _ = _ := by unfold value slope; ring

private theorem rootSlope_hasDeriv {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt rootSlope c t := by
  have hv := zero_lt_one.trans_le (value_ge ht.le)
  have hq := Real.sqrt_pos.mpr hv
  have hd := (value_hasDeriv t).sqrt hv.ne'
  have h := (slope_hasDeriv t).fun_div (hd.const_mul 2) (by positivity)
  refine ⟨_,?_,h⟩
  refine div_nonneg ?_ (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hq
  convert! (discriminant ht) using 1
  field_simp
  linear_combination 2 * (4+12*t) * Real.sq_sqrt hv.le

private theorem rootProfile_hasDeriv (hr : 0 < r) (hr' : r < 6) (hq : 0 < q r) :
    HasDerivAt rootProfile (rootSlope (q r) * (q r^2/r)) r := by
  have hv := zero_lt_one.trans_le (value_ge hq.le)
  exact ((value_hasDeriv (q r)).sqrt hv.ne').comp r (q_hasDeriv hr hr')

private theorem radial_sign (hr : 0 < r) (hr' : r ≤ 5) :
    0 ≤ deriv rootProfile r ∧ 0 ≤ deriv rootProfile r + r * deriv (deriv rootProfile) r := by
  have h6 : r < 6 := by linarith
  have hq := q_pos hr hr'
  have hs : 0 ≤ rootSlope (q r) := by unfold rootSlope slope; positivity
  have h1 := (rootProfile_hasDeriv hr h6 hq).deriv
  obtain ⟨c,hc,hc'⟩ := rootSlope_hasDeriv hq
  have hq' := q_hasDeriv hr h6
  have he : deriv rootProfile =ᶠ[𝓝 r] fun t => rootSlope (q t) * (q t^2/t) := by
    filter_upwards [lt_mem_nhds hr, gt_mem_nhds h6,
      hq'.continuousAt.eventually (lt_mem_nhds hq)] with t ht ht' hqt
    exact (rootProfile_hasDeriv ht ht' hqt).deriv
  have h2 := ((hc'.comp r hq').fun_mul
    ((hq'.fun_pow 2).fun_div (hasDerivAt_id' r) hr.ne')).congr_of_eventuallyEq he
  rw [h1,h2.deriv]
  refine ⟨by positivity,?_⟩
  calc
    0 ≤ (c*q r^4 + 2*rootSlope (q r)*q r^3)/r := by positivity
    _ = _ := by simp only [Function.comp_apply]; norm_num; field_simp; ring

/-- The sign needed for a translate of the squared coordinate radius. -/
theorem rootProfile_positive (hr : 0 < r) (hr' : r ≤ 5) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    0 ≤ deriv rootProfile r + s * deriv (deriv rootProfile) r := by
  obtain ⟨h₀,h₁⟩ := radial_sign hr hr'
  rcases le_total 0 (deriv (deriv rootProfile) r) with h|h
  · exact add_nonneg h₀ (mul_nonneg hs h)
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hsr h))

end PDEWeak.RoughModel
