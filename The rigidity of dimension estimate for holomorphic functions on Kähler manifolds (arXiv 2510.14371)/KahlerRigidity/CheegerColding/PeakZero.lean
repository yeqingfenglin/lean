import KahlerRigidity.LiuApplications

/-!
# A quantitative exclusion radius at a Gaussian maximum

A zero at q makes the squared modulus divided by its distance to q
continuous, including at q itself. The radial maximum test then forces
a maximum on the outer sphere. The comparison costs only a universal
factor, independent of the original growth degree.
-/

noncomputable section
set_option autoImplicit false

open Filter Real Metric
open scoped Topology
namespace KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p q x : X} {f : X → ℂ}

private theorem quotient_continuous (hg : InteriorGradient q A) (hf : f ∈ A)
    (hc : Continuous f) (hq : f q = 0) :
    Continuous (fun z => ‖f z‖^2 / dist q z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : q = z
  · subst z
    obtain ⟨C,hC,hgrad⟩ := hg
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall q 2).exists_isMaxOn
      ⟨q,mem_closedBall_self (by norm_num)⟩ hc.norm.continuousOn
    let M := ‖f w‖ + 1
    have hM : 0 < M := by unfold M; positivity
    have hb (y : X) (hy : dist q y ≤ 2*1) : ‖f y‖ ≤ M := by
      have hy' : y ∈ closedBall q 2 := by rwa [mem_closedBall,dist_comm,← mul_one (2 : ℝ)]
      exact (show ‖f y‖ ≤ ‖f w‖ from hw hy').trans (by unfold M; linarith)
    change Tendsto _ _ (𝓝 (‖f q‖^2 / dist q q))
    rw [dist_self, div_zero]
    have ht : Tendsto (fun y => (C*M)^2 * dist q y) (𝓝 q) (𝓝 0) := by
      simpa using! (continuous_const.mul (continuous_const.dist continuous_id) :
        Continuous (fun y => (C*M)^2 * dist q y)).tendsto q
    refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ ht
    filter_upwards [ball_mem_nhds q zero_lt_one] with y hy
    have hqy : dist q y ≤ 1 := (dist_comm q y).trans_le (mem_ball.mp hy).le
    have h := hgrad f hf 1 M zero_lt_one hM hb q y (by simp) hqy
    rw [hq,dist_zero_left,div_one] at h
    rcases dist_nonneg (x := q) (y := y) |>.eq_or_lt with hd|hd
    · rw [← hd,div_zero,mul_zero]
    · rw [div_le_iff₀ hd]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  · exact (hc.norm.continuousAt.pow 2).div (continuousAt_const.dist continuousAt_id)
      (dist_ne_zero.mpr hz)

private theorem log_profile {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (b a : ℝ) :
    log (u / r * (exp b * exp (a*r))) = log u + b + a*r - log r := by
  rw [log_mul (by positivity) (by positivity),log_div hu.ne' hr.ne',
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
  ring


/-- At a nonzero weighted peak the distance to the zero set is at least
exp(-2)/a. The only geometric input in this lemma is the contact test. -/
theorem no_zero_near_peak (hg : InteriorGradient q A) (hf : f ∈ A)
    (hc : Continuous f) {a τ : ℝ} (ha : 0 < a)
    (hx : f x ≠ 0)
    (hmax : ∀ y, ‖f y‖^2 * exp (-τ * dist p y ^ 2) ≤ ‖f x‖^2 * exp (-τ * dist p x ^ 2))
    (hcontact : ∀ z, f z ≠ 0 → 0 < dist q z → a * dist q z < 1 →
      ¬ IsLocalMax (fun y => log (‖f y‖^2) + (-τ) * dist p y ^ 2 +
        a * dist q y - log (dist q y)) z)
    (hnear : a * dist q x ≤ exp (-2)) : f q ≠ 0 := by
  intro hq
  have hr : 0 < dist q x := dist_pos.mpr (fun h => hx (h ▸ hq))
  let W (y : X) := ‖f y‖^2 * exp (-τ * dist p y ^ 2)
  let P (y : X) := ‖f y‖^2 / dist q y * (exp (-τ * dist p y ^ 2) * exp (a * dist q y))
  have hP : Continuous P := (quotient_continuous hg hf hc hq).mul (by fun_prop)
  have hsmall : a * dist q x < 1 := hnear.trans_lt (exp_lt_one_iff.mpr (by norm_num))
  have hxin : x ∈ closedBall q (1/a) := by
    rw [mem_closedBall,dist_comm,le_div_iff₀ ha,mul_comm]
    exact hsmall.le
  have hxp : 0 < P x := by
    have := norm_pos_iff.mpr hx
    unfold P
    positivity
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall q (1/a)).exists_isMaxOn ⟨x,hxin⟩ hP.continuousOn
  have hxz : P x ≤ P z := hm hxin
  have hzp := hxp.trans_le hxz
  have hzne : f z ≠ 0 := by
    intro he
    simp [P,he] at hzp
  have hzr : 0 < dist q z := dist_pos.mpr (fun h => hzne (h ▸ hq))
  rcases (mem_closedBall.mp hz).eq_or_lt with hb|hi
  · have hzb : a * dist q z = 1 := by rw [dist_comm,hb]; field_simp
    have hw : 0 < W x := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (exp_pos _)
    have hzle : P z ≤ W x * (a * exp 1) := by
      calc
        P z = W z * (a * exp 1) := by
          unfold P W
          rw [hzb,dist_comm q z,hb]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmax z) (by positivity)
    have hlow : W x * (a * exp 1) < P x := by
      rw [show P x = W x * (exp (a * dist q x) / dist q x) by unfold P W; ring]
      apply mul_lt_mul_of_pos_left _ hw
      rw [lt_div_iff₀ hr, mul_right_comm]
      calc
        a * dist q x * exp 1 ≤ exp (-2) * exp 1 :=
          mul_le_mul_of_nonneg_right hnear (exp_pos _).le
        _ < exp (a * dist q x) := by
          rw [← exp_add,exp_lt_exp]
          linarith [mul_pos ha hr]
    exact hlow.not_ge (hxz.trans hzle)
  · have hzi : a * dist q z < 1 := by
      rwa [dist_comm,mul_comm,← lt_div_iff₀ ha]
    apply hcontact z hzne hzr hzi
    have hdq : ContinuousAt (fun y => dist q y) z := continuousAt_const.dist continuousAt_id
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hi),
      hc.continuousAt.eventually (isOpen_ne.mem_nhds hzne),
      hdq.eventually (lt_mem_nhds hzr)] with y hy hyf hyr
    have hyy := sq_pos_of_pos (norm_pos_iff.mpr (show f y ≠ 0 from hyf))
    have hpy : 0 < P y := by
      have : 0 < dist q y := hyr
      unfold P
      positivity
    have hlog := log_le_log hpy (show P y ≤ P z from hm (ball_subset_closedBall hy))
    unfold P at hlog
    rw [log_profile hyy hyr, log_profile (sq_pos_of_pos (norm_pos_iff.mpr hzne)) hzr] at hlog
    exact hlog

end KahlerRigidity.CheegerColding
