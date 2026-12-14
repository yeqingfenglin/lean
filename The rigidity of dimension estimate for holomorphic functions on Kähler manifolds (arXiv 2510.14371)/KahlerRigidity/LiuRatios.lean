import KahlerRigidity.LiuMaximumModulus
import KahlerRigidity.Taylor

/-! # Liu's two sharp monotonicity formulas -/

noncomputable section
open Filter Set Real
open scoped Topology

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
  {A : Subalgebra ℂ (X → ℂ)} {f : X → ℂ}

private theorem max_le_power (h : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    {a b r s R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R)
    (hrR : r < R) (hi : ∀ z, dist p z ≤ r → ‖f z‖ ≤ a * r ^ b)
    (ho : ∀ z, dist p z = R → ‖f z‖ ≤ a * R ^ b) :
    maxModulus p f s / s ^ b ≤ a := by
  obtain ⟨x,hx,he⟩ := (maxModulus_spec p hc (hr.trans_le hs)).1
  rw [div_le_iff₀ (rpow_pos_of_pos (hr.trans_le hs) b), he]
  rcases le_total (dist p x) r with hle|hle
  · exact (hi x hle).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le hs hb) ha.le)
  exact (h _ hf _ _ _ _ ha hr hrR (fun z hz => hi z hz.le) ho x hle (hx.trans hS)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hx hb) ha.le)

omit [ProperSpace X] in
private theorem continuous_ratio (p : X) (f : X → ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun t : ℝ => maxModulus p f r / r ^ t) :=
  continuous_const.div (continuous_const.rpow continuous_id (fun _ => .inl hr.ne'))
    (fun _ => (rpow_pos_of_pos hr _).ne')

/-- Growth at infinity of real order t makes the ratio M(r)/r^t nonincreasing. -/
theorem ratio_antitone (h : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) {t : ℝ} (ht : t ∈ exponents p f) :
    AntitoneOn (fun r : ℝ => maxModulus p f r / r ^ t) (Ioi 0) := by
  intro r hr s hs hrs
  change 0 < r at hr
  change 0 < s at hs
  obtain ⟨ht,C,hC,hglobal⟩ := ht
  apply le_of_tendsto_of_tendsto
    ((continuous_ratio p f hs).continuousWithinAt (x := t) (s := Ioi t)).tendsto
    ((continuous_ratio p f hr).continuousWithinAt (x := t) (s := Ioi t)).tendsto
  filter_upwards [self_mem_nhdsWithin] with b hb
  change t < b at hb
  let a := maxModulus p f r / r ^ b
  have ha : 0 < a := div_pos (maxModulus_pos h hf hc hn hr) (rpow_pos_of_pos hr b)
  have hlarge : Tendsto (fun R : ℝ => (C * 2 ^ t) * R ^ (t - b)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul (C * 2 ^ t)
  obtain ⟨R,hR,hR',hRb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop s).and (hlarge.eventually (gt_mem_nhds ha)))).exists
  have hR₀ := hs.trans hR'
  apply max_le_power h hf hc ha (ht.trans hb.le) hr hrs hR'.le (hrs.trans_lt hR')
  · unfold a
    rw [div_mul_cancel₀ _ (rpow_pos_of_pos hr b).ne']
    exact (maxModulus_spec p hc hr).2
  · intro z hz
    refine (hglobal z).trans ?_
    rw [hz]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity : 0 ≤ 1 + R)
      (by linarith : 1 + R ≤ 2 * R) ht) hC).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR₀.le, ← mul_assoc]
    rw [rpow_sub hR₀, ← mul_div_assoc] at hRb
    exact ((div_lt_iff₀ (rpow_pos_of_pos hR₀ b)).mp hRb).le

/-- Vanishing of all Taylor terms of degree less than k makes M(r)/r^k
nondecreasing. Neither polynomial growth nor exact order is needed. -/
theorem ratio_monotone {σ : Type*} [Fintype σ] (c : AnalyticCoordinates σ A p)
    (h : ThreeCircle p A) (u : A) (hc : Continuous u.val) (hn : u.val ≠ 0)
    {k : ℕ} (hv : ∀ b, weight b < k → c.taylor b u = 0) :
    MonotoneOn (fun r : ℝ => maxModulus p u.val r / r ^ (k : ℝ)) (Ioi 0) := by
  intro s hs R hR hsR
  change 0 < s at hs
  change 0 < R at hR
  by_cases hk : k = 0
  · obtain ⟨x,hx,he⟩ := (maxModulus_spec p hc hs).1
    simpa [hk, he] using he.trans_le ((maxModulus_spec p hc hR).2 x (hx.trans hsR))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨M,hM,hlocal⟩ := c.vanishing_bound u hv
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hlocal
  apply le_of_tendsto_of_tendsto
    ((continuous_ratio p u.val hs).continuousWithinAt (x := (k : ℝ)) (s := Iio (k : ℝ))).tendsto
    ((continuous_ratio p u.val hR).continuousWithinAt (x := (k : ℝ)) (s := Iio (k : ℝ))).tendsto
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hk')] with b hb hb'
  change b < (k : ℝ) at hb
  let a := maxModulus p u.val R / R ^ b
  have ha : 0 < a := div_pos (maxModulus_pos h u.property hc hn hR) (rpow_pos_of_pos hR b)
  have hsmall : Tendsto (fun r : ℝ => M * r ^ ((k : ℝ) - b)) (𝓝[>] 0) (𝓝 0) := by
    have hh := Real.continuousAt_rpow_const 0 ((k : ℝ) - b) (.inr (sub_nonneg.mpr hb.le))
    simpa [Real.zero_rpow (sub_pos.mpr hb).ne'] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul M
  obtain ⟨r,hr,hrδ,hrs,hrb⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)).and
    (hsmall.eventually (gt_mem_nhds ha))))).exists
  change 0 < r at hr
  apply max_le_power h u.property hc ha (le_of_lt hb') hr hrs.le hsR (hrs.trans_le hsR)
  · intro z hz
    have hl := hδ' (y := z) (by rw [dist_comm]; exact hz.trans_lt hrδ)
    refine hl.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hz k) hM).trans ?_)
    rw [rpow_sub hr, rpow_natCast, ← mul_div_assoc] at hrb
    exact ((div_lt_iff₀ (rpow_pos_of_pos hr b)).mp hrb).le
  · intro z hz
    unfold a
    rw [div_mul_cancel₀ _ (rpow_pos_of_pos hR b).ne']
    exact (maxModulus_spec p hc hR).2 z hz.le

/-- The upper monotonicity persists at the infimum, even without an
a priori growth bound at that exponent. -/
theorem ratio_antitone_degree (h : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) (hg : (exponents p f).Nonempty) :
    AntitoneOn (fun r : ℝ => maxModulus p f r / r ^ sInf (exponents p f)) (Ioi 0) := by
  intro r hr s hs hrs
  have hb : BddBelow (exponents p f) := ⟨0,fun t ht => ht.1⟩
  have hclosed := isClosed_le (continuous_ratio p f (show 0 < s from hs))
    (continuous_ratio p f (show 0 < r from hr))
  exact closure_minimal (fun t ht => ratio_antitone h hf hc hn ht hr hs hrs)
    hclosed (csInf_mem_closure hg hb)

/-- Exact radial homogeneity of the maximum modulus in the extremal case
used by the line-splitting argument. This does not assert a splitting. -/
theorem extremal_maxModulus {σ : Type*} [Fintype σ] (c : AnalyticCoordinates σ A p)
    (h : ThreeCircle p A) (u : A) (hc : Continuous u.val) (hn : u.val ≠ 0)
    {k : ℕ} (ho : HasOrder c.taylor u k) (hg : (exponents p u.val).Nonempty)
    (he : sInf (exponents p u.val) = (k : ℝ)) {r : ℝ} (hr : 0 < r) :
    maxModulus p u.val r = maxModulus p u.val 1 * r ^ k := by
  have hm := ratio_monotone c h u hc hn ho.1
  have ha := ratio_antitone_degree h u.property hc hn hg
  rw [he] at ha
  have heq : maxModulus p u.val r / r ^ (k : ℝ) =
      maxModulus p u.val 1 / (1 : ℝ) ^ (k : ℝ) := by
    have h₁ : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_one
    rcases le_total r 1 with hle|hle
    · exact le_antisymm (hm hr h₁ hle) (ha hr h₁ hle)
    · exact le_antisymm (ha h₁ hr hle) (hm h₁ hr hle)
  rw [one_rpow, div_one, div_eq_iff (rpow_pos_of_pos hr _).ne', rpow_natCast] at heq
  exact heq

end KahlerRigidity.Liu
