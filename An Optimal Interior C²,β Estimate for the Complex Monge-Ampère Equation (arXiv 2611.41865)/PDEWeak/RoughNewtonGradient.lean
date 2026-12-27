import PDEWeak.RoughNewtonBounded
import PDEWeak.RoughHessianTests

/-!
# From the distributional Hessian to the Lipschitz gradient

At each fixed pair of unit directions we test the weak derivative with
the translated mollifier. The unit mass and positivity give the same
bound on the smooth Hessian on every smaller ball, eventually in the
mollification index. Convexity then yields the gradient estimate with
no increase in the constant.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory PshLines
open scoped Topology ContDiff ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton
open Rough
variable {n : ℕ} {o x z : ComplexModel n} {u : ComplexModel n → ℝ} {r R A : ℝ}
local notation "X" => ComplexModel n

/-- The shrinking support eventually fits any fixed positive margin. -/
private theorem support_eventually (hr : r < R) (o : X) :
    ∀ᶠ j in atTop, ∀ y ∈ ball o r, tsupport (kernel j y) ⊆ ball o R := by
  have ht : Tendsto (fun j => (bump n j).rOut) atTop (𝓝 0) :=
    tendsto_shrinkingBump_rOut (1/32) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hr))] with j hj y hy
  apply (tsupport_mollifier_translate_subset volume (bump n j) y).trans
  intro w hw
  exact mem_ball.mpr (by linarith [dist_triangle w y o,mem_ball.mp hy,mem_closedBall.mp hw])

/-- Local C¹ regularity suffices for pointwise convergence of the gradients. -/
private theorem approx_gradient_limit (hd : ContDiffOn ℝ 1 u (ball o 1)) (hx : x ∈ ball o 1) :
    Tendsto (fun j => fderiv ℝ (approx u j) x) atTop (𝓝 (fderiv ℝ u x)) := by
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  let φ : ContDiffBump x := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  let w (y : X) := φ y * u y
  have hw : ContDiff ℝ 1 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport φ
    · rw [φ.tsupport_eq] at hy
      exact φ.contDiff.contDiffAt.mul (hd.contDiffAt (isOpen_ball.mem_nhds (hsub hy)))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y' hy'
    change φ y' = 0 at hy'
    unfold w
    rw [hy',zero_mul]
  have he : EqOn w u (ball x (s/2)) := by
    intro y hy
    unfold w
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  have ht := (uniform_gradient_radius (o := x) (R := 2) hw.contDiffOn
    (r := 1) one_pos (by norm_num)).tendsto_at (mem_ball_self one_pos)
  have hwx := he.eventuallyEq_of_mem (ball_mem_nhds x (half_pos hs))
  rw [hwx.fderiv_eq] at ht
  apply ht.congr'
  filter_upwards [support_eventually (half_lt_self (half_pos hs)) x] with j hj
  have he' : approx w j =ᶠ[𝓝 x] approx u j := by
    filter_upwards [ball_mem_nhds x (half_pos (half_pos hs))] with y hy
    unfold approx mollify translationPairing
    apply integral_congr_ae
    filter_upwards with a
    by_cases ha : kernel j y a = 0
    · change w a * kernel j y a = u a * kernel j y a
      rw [ha,mul_zero,mul_zero]
    rw [he (hj y hy (subset_tsupport _ ha))]
  exact he'.fderiv_eq

theorem BoundedHessian.approx_bound (h : BoundedHessian o u A) (hA : 0 ≤ A)
    (hu : Continuous u) {j : ℕ} (hs : tsupport (kernel j z) ⊆ ball o 1) :
    ‖fderiv ℝ (fderiv ℝ (approx u j)) z‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hA
  intro b hb
  obtain ⟨G,hG,_,hbound⟩ := h a b ha hb
  have he : realHessian (approx u j) z a b = ∫ y, G y * kernel j z y := by
    rw [hG _ (kernel_contDiff j z) hs]
    unfold approx mollify
    rw [realHessian_translationPairing hu.locallyIntegrable
      (bump n j).hasCompactSupport_normed (bump n j).contDiff_normed]
    apply integral_congr_ae
    filter_upwards with y
    rw [← realHessian_eq_fderiv]
    exact congrArg (u y * ·) (realHessian_comp_sub _ z y a b).symm
  rw [← realHessian_eq_fderiv,he]
  have hk : Integrable (kernel j z) volume :=
    (kernel_contDiff j z).continuous.integrable_of_hasCompactSupport (kernel_compact j z)
  refine (norm_integral_le_of_norm_le (hk.const_mul A) ?_).trans ?_
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hbound] with y hy
    have hn : 0 ≤ kernel j z y := (bump n j).nonneg_normed _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    by_cases hy' : y ∈ ball o 1
    · exact mul_le_mul_of_nonneg_right (hy hy') hn
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy'),mul_zero,mul_zero]
  rw [integral_const_mul]
  unfold kernel
  rw [integral_sub_right_eq_self,(bump n j).integral_normed,mul_one]

theorem BoundedHessian.gradient [NeZero n] (h : BoundedHessian o u A) (hA : 0 ≤ A)
    (hu : Continuous u) (hd : ContDiffOn ℝ 1 u (ball o 1)) :
    ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
      ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ A * dist y x := by
  intro x hx y hy
  obtain ⟨r,hs,hr⟩ := exists_between (max_lt (mem_ball.mp hx) (mem_ball.mp hy))
  have hx' : x ∈ ball o r := mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) hs)
  have hy' : y ∈ ball o r := mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) hs)
  have ht := ((approx_gradient_limit hd hy).sub (approx_gradient_limit hd hx)).norm
  apply le_of_tendsto ht
  filter_upwards [support_eventually hr o] with j hj
  have hdiff := ((two hu j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [dist_eq_norm]
  exact (convex_ball o r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) (fun z hz => h.approx_bound hA hu (hj z hz)) hx' hy'

end PDEWeak.RoughNewton
