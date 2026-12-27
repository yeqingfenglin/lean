import PDEWeak.RoughModelRadialFirst
import PDEWeak.RoughModelScalarBase
import InteriorCMA.GreenLocal

/-!
# Initial gradient regularity of the logarithmic model

The coordinate factor in the gradient compensates for the logarithmic
modulus of the scalar coefficient. The estimate for two nonzero radii
uses log (b / a) ≤ b / a - 1. At the origin the derivative of the
profile follows directly from its difference quotient.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Metric Set Filter InnerProductSpace InteriorCMA
open scoped ContDiff Topology RealInnerProductSpace ENNReal
noncomputable section
namespace PDEWeak.RoughModel

theorem profile_first_nonneg {r : ℝ} (hr : 0 ≤ r) (h5 : r ≤ 5) :
    HasDerivAt profile (q r + q r ^ 2) r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have hq := (q_cont (r := 0) le_rfl h5).tendsto
    rw [q_zero] at hq
    simp only [q_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (hq.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [profile, smul_eq_mul, show t ≠ 0 from ht]
  rw [← profile_deriv h h5]
  exact ((profile_smooth h h5).differentiableAt (by simp)).hasDerivAt

private def weight (a : ℝ) := q (a^2) + q (a^2)^2

private theorem weight_bound {a : ℝ} (ha : a^2 ≤ 5) : |weight a| ≤ 2 := by
  obtain ⟨h,h'⟩ := q_range (sq_nonneg _) ha
  unfold weight
  rw [abs_of_nonneg (add_nonneg h (sq_nonneg _))]
  nlinarith

private theorem weight_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h5 : b^2 ≤ 5) :
    |weight b - weight a| * a ≤ 6 * (b-a) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [mul_zero, sub_zero]
    exact mul_nonneg (by norm_num) hab
  have hb := h.trans_le hab
  have ha5 := (pow_le_pow_left₀ h.le hab 2).trans h5
  obtain ⟨ha₀,ha₁⟩ := q_range (sq_nonneg _) ha5
  obtain ⟨hb₀,hb₁⟩ := q_range (sq_nonneg _) h5
  have ha' : 0 < a^2 := by positivity
  have hb' : 0 < b^2 := by positivity
  have hqa : 8 - Real.log (a^2) ≠ 0 := by linarith [Real.log_le_sub_one_of_pos ha']
  have hqb : 8 - Real.log (b^2) ≠ 0 := by linarith [Real.log_le_sub_one_of_pos hb']
  have he : q (b^2) - q (a^2) =
      q (b^2) * q (a^2) * (Real.log (b^2) - Real.log (a^2)) := by
    rw [q, q, if_neg ha'.ne', if_neg hb'.ne']
    field_simp
    ring
  have hl := sub_nonneg.mpr (Real.log_le_log ha' (pow_le_pow_left₀ h.le hab 2))
  have hp : 0 ≤ q (b^2) - q (a^2) := by
    rw [he]
    exact mul_nonneg (mul_nonneg hb₀ ha₀) hl
  have hq : (q (b^2) - q (a^2)) * a ≤ 2 * (b-a) := by
    rw [he]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hl (mul_le_one₀ hb₁ ha₀ ha₁)) h.le)
    have hg := Real.log_le_sub_one_of_pos (div_pos hb h)
    rw [Real.log_div hb.ne' h.ne'] at hg
    have hm := mul_le_mul_of_nonneg_right hg h.le
    rw [sub_mul (b / a), div_mul_cancel₀ _ h.ne', one_mul] at hm
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith
  have he' : weight b - weight a =
      (1 + q (b^2) + q (a^2)) * (q (b^2) - q (a^2)) := by unfold weight; ring
  rw [he', abs_of_nonneg (mul_nonneg (by positivity) hp), mul_assoc]
  exact (mul_le_mul (show 1 + q (b^2) + q (a^2) ≤ 3 by linarith)
    hq (mul_nonneg hp h.le) (by norm_num)).trans_eq (by ring)

private def part (x : Space) := weight ‖x 0‖ • x 0

private theorem part_ordered {x y : Space} (hy : y ∈ ball (0:Space) 2)
    (hxy : ‖x 0‖ ≤ ‖y 0‖) : ‖part y - part x‖ ≤ 8 * ‖y-x‖ := by
  have h5 : ‖y 0‖^2 ≤ 5 := (radial_lt hy).le.trans (by norm_num)
  have hd : ‖y 0 - x 0‖ ≤ ‖y-x‖ := PiLp.norm_apply_le (y-x) 0
  have he : part y - part x = weight ‖y 0‖ • (y 0 - x 0) +
      (weight ‖y 0‖ - weight ‖x 0‖) • x 0 := by
    simp only [part, smul_sub, sub_smul, sub_add_sub_cancel]
  rw [he]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := (norm_sub_norm_le (y 0) (x 0)).trans hd
  linarith only [weight_diff (norm_nonneg _) hxy h5, h,
    mul_le_mul (weight_bound h5) hd (norm_nonneg _) (by norm_num)]

private theorem part_bound {x y : Space} (hx : x ∈ ball (0:Space) 2)
    (hy : y ∈ ball (0:Space) 2) : ‖part y - part x‖ ≤ 8 * ‖y-x‖ := by
  rcases le_total ‖x 0‖ ‖y 0‖ with h|h
  · exact part_ordered hy h
  rw [norm_sub_rev, norm_sub_rev y]
  exact part_ordered hx h

private theorem solution_hasFDeriv {x : Space} (hx : x ∈ ball (0:Space) 2) :
    HasFDerivAt solution
      (2 • innerSL ℝ x + weight ‖x 0‖ • fderiv ℝ radial x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add
    ((profile_first_nonneg (radial_nonneg x) ((radial_lt hx).le.trans (by norm_num))).comp_hasFDerivAt
      x (radial_smooth.differentiable (by simp) x).hasFDerivAt)

private theorem solution_deriv {x : Space} (hx : x ∈ ball (0:Space) 2) (a : Space) :
    fderiv ℝ solution x a = 2 * ⟪x,a⟫ + 2 * ⟪part x,a 0⟫ := by
  rw [(solution_hasFDeriv hx).fderiv]
  simp only [add_apply, two_smul, smul_apply,
    smul_eq_mul, innerSL_apply_apply, radial_fderiv, part, real_inner_smul_left]
  ring

theorem solution_gradient_lipschitz {x y : Space}
    (hx : x ∈ ball (0:Space) 2) (hy : y ∈ ball (0:Space) 2) :
    ‖fderiv ℝ solution y - fderiv ℝ solution x‖ ≤ 18 * dist y x := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [sub_apply, solution_deriv hy, solution_deriv hx, Real.norm_eq_abs]
  have he : 2 * ⟪y,a⟫ + 2 * ⟪part y,a 0⟫ - (2 * ⟪x,a⟫ + 2 * ⟪part x,a 0⟫) =
      2 * ⟪y-x,a⟫ + 2 * ⟪part y-part x,a 0⟫ := by rw [inner_sub_left, inner_sub_left]; ring
  rw [he]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := (abs_real_inner_le_norm (part y-part x) (a 0)).trans
    (mul_le_mul (part_bound hx hy) (PiLp.norm_apply_le a 0) (norm_nonneg _) (by positivity))
  linarith only [hp, abs_real_inner_le_norm (y-x) a]

private theorem solution_value_bound {x : Space} (hx : x ∈ ball (0:Space) 2) :
    ‖solution x‖ ≤ 8 := by
  have hr := radial_nonneg x
  have hr' := radial_lt hx
  have hnorm : ‖x‖^2 ≤ 4 := by nlinarith [norm_nonneg x, mem_ball_zero_iff.mp hx]
  obtain ⟨hq,hq'⟩ := q_range hr (by linarith)
  rw [Real.norm_eq_abs, solution, profile, abs_of_nonneg (by positivity)]
  linarith [mul_le_of_le_one_right hr hq']

private theorem solution_deriv_bound {x : Space} (hx : x ∈ ball (0:Space) 2) :
    ‖fderiv ℝ solution x‖ ≤ 36 := by
  have h0 : (0:Space) ∈ ball (0:Space) 2 := mem_ball_self (by norm_num)
  have hz : fderiv ℝ solution 0 = 0 := by
    ext a
    simp [solution_deriv h0, part]
  have h := solution_gradient_lipschitz h0 hx
  rw [hz, sub_zero] at h
  linarith [mem_ball.mp hx]

private theorem solution_holder : GradientBound solution (ball (0:Space) 2) (1/2) 36 := by
  refine ⟨fun _ hx => (solution_hasFDeriv hx).differentiableAt, ?_⟩
  intro x hx y hy
  apply (solution_gradient_lipschitz hx hy).trans
  rw [← Real.sqrt_eq_rpow]
  have hd : dist y x ≤ 4 := by
    linarith [dist_triangle y 0 x, mem_ball.mp hx, mem_ball.mp hy, dist_comm 0 x]
  have hs : Real.sqrt (dist y x) ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  nlinarith [Real.sq_sqrt (dist_nonneg (x := y) (y := x)), Real.sqrt_nonneg (dist y x)]

/-- The initial hypothesis in dimension two holds with exponent 1/2. -/
theorem solution_initial :
    ContDiffOn ℝ 1 solution (ball (0:Space) 2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ c1HolderNorm solution (ball 0 2) (1/2) ≤ ENNReal.ofReal M := by
  refine ⟨solution_holder.one (by norm_num), 8 + 36 + 36, by norm_num, ?_⟩
  rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact add_le_add (add_le_add
    ((supNormOn_le_iff (by norm_num)).mpr (fun _ hx => solution_value_bound hx))
    ((supNormOn_le_iff (by norm_num)).mpr (fun _ hx => solution_deriv_bound hx)))
    ((holderSeminormOn_le_iff (by norm_num) (by norm_num)).mpr solution_holder.holder)

end PDEWeak.RoughModel
