import KahlerRigidity.ThreeCircle

/-!
# Liu's annular argument

A strict local test at nonzero values suffices. The maximized quotient is
continuous even at a zero. Only its logarithm near a positive maximum enters
the second derivative test. The shift is removed after taking the maximum.
-/

noncomputable section
namespace KahlerRigidity.Liu

open Filter Real Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {p : X} {f : X → ℂ}

/-- The local strict maximum excluded by the complex radial Hessian test. -/
def StrictTest (p : X) (f : X → ℂ) : Prop :=
  ∀ (x : X) (b ε : ℝ), f x ≠ 0 → 0 < b → 0 < ε → ε < dist p x →
    ¬ IsLocalMax (fun y => log (‖f y‖ ^ 2) + (-2 * b) * log (dist p y - ε)) x

/-- Local version for a function defined on an open set. -/
def StrictTestOn (p : X) (f : X → ℂ) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ b ε : ℝ, f x ≠ 0 → 0 < b → 0 < ε → ε < dist p x →
    ¬ IsLocalMax (fun y => log (‖f y‖ ^ 2) + (-2 * b) * log (dist p y - ε)) x

/-- The positive slopes at one outer radius suffice for log convexity. -/
def IncreasingComparison (p : X) (f : X → ℂ) (R : ℝ) : Prop :=
  ∀ a b r : ℝ, 0 < a → 0 < b → 0 < r → r < R →
    (∀ y, dist p y = r → ‖f y‖ ≤ a * r ^ b) →
    (∀ y, dist p y = R → ‖f y‖ ≤ a * R ^ b) →
    ∀ y, r ≤ dist p y → dist p y ≤ R → ‖f y‖ ≤ a * dist p y ^ b

theorem increasing_of_threeCircle {A : Subalgebra ℂ (X → ℂ)}
    (h : ThreeCircle p A) (hf : f ∈ A) (R : ℝ) : IncreasingComparison p f R :=
  fun a b r ha _ => h f hf a b r R ha

private theorem shifted [ProperSpace X] {U : Set X} {a b r R ε : ℝ}
    (hU : IsOpen U) (hR : Metric.closedBall p R ⊆ U)
    (hf : ContinuousOn f U) (ht : StrictTestOn p f U)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (he : ε < r)
    (hin : ∀ y, dist p y = r → ‖f y‖ ≤ a * r ^ b)
    (hout : ∀ y, dist p y = R → ‖f y‖ ≤ a * R ^ b)
    (y : X) (hy : r ≤ dist p y) (hy' : dist p y ≤ R) :
    ‖f y‖ / (dist p y - ε) ^ b ≤
      max (a * r ^ b / (r - ε) ^ b) (a * R ^ b / (R - ε) ^ b) := by
  let S := {z : X | r ≤ dist p z ∧ dist p z ≤ R}
  let F := fun z => ‖f z‖ / (dist p z - ε) ^ b
  have hSU : S ⊆ U := fun z hz => hR (Metric.mem_closedBall.mpr
    ((dist_comm z p).trans_le hz.2))
  have hc : IsCompact S := by
    apply (isCompact_closedBall p R).of_isClosed_subset
    · exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
        (isClosed_le (continuous_const.dist continuous_id) continuous_const)
    · intro z hz
      rw [Metric.mem_closedBall, dist_comm]
      exact hz.2
  have hF : ContinuousOn F S := by
    intro z hz
    have h : 0 < dist p z - ε := sub_pos.mpr (he.trans_le hz.1)
    exact ((hf.continuousAt (hU.mem_nhds (hSU hz))).norm.div
      (((continuous_const.dist continuous_id).continuousAt.sub continuousAt_const).rpow_const
        (.inl h.ne')) (Real.rpow_pos_of_pos h b).ne').continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨y,hy,hy'⟩ hF
  refine (hmax (show y ∈ S from ⟨hy,hy'⟩)).trans ?_
  have hxε := he.trans_le hx.1
  rcases hx.1.eq_or_lt with hr|hr
  · refine le_max_of_le_left ?_
    unfold F
    rw [← hr]
    exact div_le_div_of_nonneg_right (hin x hr.symm)
      (Real.rpow_nonneg (sub_nonneg.mpr he.le) b)
  rcases hx.2.eq_or_lt with hR|hR
  · refine le_max_of_le_right ?_
    unfold F
    rw [hR]
    exact div_le_div_of_nonneg_right (hout x hR)
      (Real.rpow_nonneg (sub_nonneg.mpr (hxε.le.trans hR.le)) b)
  have hr0 := hε.trans he
  by_cases hn : f x = 0
  · refine le_max_of_le_left ?_
    simp only [F, hn, norm_zero, zero_div]
    have : 0 < r - ε := sub_pos.mpr he
    positivity
  exfalso
  apply ht x (hSU hx) b ε hn hb hε hxε
  have hlog (z : X) (hnz : f z ≠ 0) (hz : ε < dist p z) :
      log (‖f z‖ ^ 2) + (-2 * b) * log (dist p z - ε) = 2 * log (F z) := by
    rw [log_pow, show F z = _ from rfl,
      log_div (norm_ne_zero_iff.mpr hnz) (rpow_pos_of_pos (sub_pos.mpr hz) b).ne',
      log_rpow (sub_pos.mpr hz)]
    norm_num
    ring
  have hd : ContinuousAt (fun z => dist p z) x := continuousAt_const.dist continuousAt_id
  filter_upwards [hd.eventually (lt_mem_nhds hr), hd.eventually (gt_mem_nhds hR),
    (hf.continuousAt (hU.mem_nhds (hSU hx))).eventually_ne hn] with z hz hz' hnz
  have hze : ε < dist p z := he.trans hz
  rw [hlog z hnz hze, hlog x hn hxε]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos (norm_pos_iff.mpr hnz) (rpow_pos_of_pos (sub_pos.mpr hze) b))
    (hmax (show z ∈ S from ⟨le_of_lt hz, le_of_lt hz'⟩))) (by norm_num)

/-- Multiplicative comparison on an annulus for increasing power barriers. -/
theorem annulus_pos_on [ProperSpace X] {U : Set X} {R : ℝ}
    (hU : IsOpen U) (hRU : Metric.closedBall p R ⊆ U)
    (hf : ContinuousOn f U) (ht : StrictTestOn p f U) :
    IncreasingComparison p f R := by
  intro a b r ha hb hr hrR hin hout y hy hy'
  have hlim (t c : ℝ) (ht : 0 < t) :
      Tendsto (fun ε : ℝ => c / (t - ε) ^ b) (𝓝[>] 0) (𝓝 (c / t ^ b)) := by
    have h : ContinuousAt (fun ε : ℝ => c / (t - ε) ^ b) 0 := by
      apply continuousAt_const.div
      · exact (continuousAt_const.sub continuousAt_id).rpow_const (.inl (by simpa using ht.ne'))
      · simpa using (rpow_pos_of_pos ht b).ne'
    simpa using h.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  have hR := hr.trans hrR
  have hxy := hr.trans_le hy
  apply (div_le_iff₀ (rpow_pos_of_pos hxy b)).mp
  have hbound := (hlim r (a*r^b) hr).max (hlim R (a*R^b) hR)
  rw [mul_div_cancel_right₀ _ (rpow_pos_of_pos hr b).ne',
      mul_div_cancel_right₀ _ (rpow_pos_of_pos hR b).ne', max_self] at hbound
  apply le_of_tendsto_of_tendsto (hlim _ _ hxy) hbound
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with ε hε he
  exact shifted hU hRU hf ht ha hb hε he hin hout y hy hy'

theorem annulus_pos [ProperSpace X] (hf : Continuous f) (ht : StrictTest p f)
    {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hrR : r < R)
    (hin : ∀ y, dist p y = r → ‖f y‖ ≤ a * r ^ b)
    (hout : ∀ y, dist p y = R → ‖f y‖ ≤ a * R ^ b)
    (y : X) (hy : r ≤ dist p y) (hy' : dist p y ≤ R) :
    ‖f y‖ ≤ a * dist p y ^ b :=
  annulus_pos_on isOpen_univ (subset_univ _) hf.continuousOn (fun x _ => ht x)
    a b r ha hb hr hrR hin hout y hy hy'

/-- Hadamard interpolation for positive upper bounds on two concentric balls.
The interior bound is written as a convex combination of their logarithms. -/
theorem log_interpolation_on {r s R m M : ℝ} (h : IncreasingComparison p f R)
    (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R)
    (hrR : r < R) (hm : 0 < m) (hmM : m ≤ M)
    (hi : ∀ y, dist p y ≤ r → ‖f y‖ ≤ m) (ho : ∀ y, dist p y ≤ R → ‖f y‖ ≤ M)
    (y : X) (hy : dist p y ≤ s) :
    ‖f y‖ ≤ exp (((log R - log s) * log m + (log s - log r) * log M) /
      (log R - log r)) := by
  let b := (log M - log m) / (log R - log r)
  let a := m / r ^ b
  have hR := hr.trans hrR
  have hM := hm.trans_le hmM
  have hd := sub_pos.mpr (log_lt_log hr hrR)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (log_le_log hm hmM)) hd.le
  have ha : 0 < a := by unfold a; positivity
  have hi' : a * r ^ b = m := div_mul_cancel₀ _ (rpow_pos_of_pos hr b).ne'
  have he (t : ℝ) (ht : 0 < t) :
      a * t ^ b = exp (((log R - log t) * log m + (log t - log r) * log M) /
        (log R - log r)) := by
    rw [← Real.exp_log (mul_pos ha (rpow_pos_of_pos ht b))]
    apply congrArg exp
    rw [log_mul ha.ne' (rpow_pos_of_pos ht b).ne', log_rpow ht]
    unfold a
    rw [log_div hm.ne' (rpow_pos_of_pos hr b).ne', log_rpow hr]
    unfold b
    field_simp
    ring
  have ho' : a * R ^ b = M := by
    rw [he R hR, sub_self, zero_mul, zero_add, mul_div_cancel_left₀ _ hd.ne', exp_log hM]
  rw [← he s (hr.trans_le hs)]
  rcases le_total (dist p y) r with hle | hge
  · rw [← hi'] at hi
    exact (hi y hle).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le hs hb) ha.le)
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb, rpow_zero, mul_one] at ho' ⊢
    exact (ho y (hy.trans hS)).trans_eq ho'.symm
  refine (h a b r ha hb hr hrR (fun z hz => hi' ▸ hi z hz.le)
    (fun z hz => ho' ▸ ho z hz.le) y hge (hy.trans hS)).trans ?_
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hy hb.le) ha.le

theorem log_interpolation {A : Subalgebra ℂ (X → ℂ)} (h : ThreeCircle p A)
    (hf : f ∈ A) {r s R m M : ℝ} (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R)
    (hrR : r < R) (hm : 0 < m) (hmM : m ≤ M)
    (hi : ∀ y, dist p y ≤ r → ‖f y‖ ≤ m) (ho : ∀ y, dist p y ≤ R → ‖f y‖ ≤ M)
    (y : X) (hy : dist p y ≤ s) :
    ‖f y‖ ≤ exp (((log R - log s) * log m + (log s - log r) * log M) /
      (log R - log r)) :=
  log_interpolation_on (increasing_of_threeCircle h hf R) hr hs hS hrR hm hmM hi ho y hy

end KahlerRigidity.Liu
