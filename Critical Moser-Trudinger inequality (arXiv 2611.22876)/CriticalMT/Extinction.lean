import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite extinction of a monotone tail

Taking the auxiliary mass parameter to be the step size to the power `2*n`
turns the exponential estimate into a contraction at half the scale. The
successive increments then have finite sum. No continuity of the tail is
required at the endpoint.
-/

set_option autoImplicit false
open Filter
namespace CriticalMT

/-- Exponential decay dominates every fixed power, uniformly for all
sufficiently small positive step sizes. -/
private theorem small_steps {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 < C)
    (H : ℝ) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      C * Real.exp (H - ((n:ℝ)/2)*d / (d^(2*n)) ^ (1/(n:ℝ))) ≤ (d/2)^k := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) ((n:ℝ)/4)
    (by positivity)
  have hpos : 0 < C * Real.exp H := by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show 0 < 1 / (C * Real.exp H) by positivity)))
  have hmax : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨2 / max 1 L,by positivity,fun d hd hd' => ?_⟩
  have hLd : L ≤ 2/d := by
    refine le_trans (le_max_right 1 L) ((le_div_iff₀ hd).mpr ?_)
    rw [mul_comm]
    exact (le_div_iff₀ hmax).mp hd'
  have h := (lt_div_iff₀ hpos).mp (hL (2/d) hLd)
  rw [Real.rpow_natCast] at h
  have he : H - ((n:ℝ)/2)*d / (d^(2*n)) ^ (1/(n:ℝ)) =
      H + -((n:ℝ)/4) * (2/d) := by
    rw [pow_mul, one_div, Real.pow_rpow_inv_natCast (sq_nonneg d) hn.ne']
    field_simp
    ring
  rw [he, Real.exp_add, ← inv_div (2:ℝ) d, inv_pow, ← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact le_trans (le_of_eq (by ring)) h.le

/-- At every dyadic scale move the level by twice the current step.
The limiting level dominates the full sequence of levels. -/
private theorem dyadic_extinction {A : ℝ → ℝ} {k : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ t : ℝ, 0 < t → 0 ≤ A t)
    (hanti : AntitoneOn A (Set.Ioi 0))
    (hdecay : Tendsto A atTop (nhds 0))
    (hnext : ∀ t d : ℝ, 0 < t → 0 < d → d ≤ δ → A t ≤ d^k → A (t+2*d) ≤ (d/2)^k) :
    ∃ t : ℝ, 0 < t ∧ A t = 0 := by
  obtain ⟨t,ht,hstart⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hdecay.eventually (gt_mem_nhds (show 0 < δ^k by positivity)))).exists
  let T := t + 4*δ
  let d := fun j : ℕ => δ*(1/2:ℝ)^j
  have hT : 0 < T := by unfold T; positivity
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  have hd' (j : ℕ) : d j ≤ δ :=
    mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have htj (j : ℕ) : 0 < T - 4*d j := by unfold T; linarith [hd' j]
  have hsucc (j : ℕ) : d (j+1) = d j / 2 := by unfold d; rw [pow_succ]; ring
  have hbound (j : ℕ) : A (T - 4*d j) ≤ (d j)^k := by
    induction j with
    | zero => simpa [T,d] using hstart.le
    | succ j ih =>
      rw [hsucc, show T - 4*(d j/2) = T - 4*d j + 2*d j by ring]
      exact hnext _ _ (htj j) (hd j) (hd' j) ih
  have hdlim : Tendsto d atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul δ
  have hlim := hdlim.pow k
  rw [zero_pow hk.ne'] at hlim
  refine ⟨T,hT,le_antisymm (ge_of_tendsto' hlim fun j => ?_) (hA T hT)⟩
  exact (hanti (Set.mem_Ioi.mpr (htj j)) (Set.mem_Ioi.mpr hT)
    (sub_le_self T (by positivity))).trans (hbound j)

/-- A nonnegative decreasing tail tending to zero vanishes at a finite level
under the exponential sublevel estimate. -/
theorem tail_extinction {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ} {C H : ℝ}
    (hC : 0 < C) (hA : ∀ t : ℝ, 0 < t → 0 ≤ A t)
    (hanti : AntitoneOn A (Set.Ioi 0))
    (hdecay : Filter.Tendsto A Filter.atTop (nhds 0))
    (hstep : ∀ t d m : ℝ, 0 < t → 0 < d → 0 < m → A t ≤ m*d →
      A (t+2*d) ≤ C * Real.exp (H - ((n:ℝ)/2)*d / m ^ (1/(n:ℝ)))) :
    ∃ t : ℝ, 0 < t ∧ A t = 0 := by
  obtain ⟨δ,hδ,hsmall⟩ := small_steps hn hC H (2*n+1)
  apply dyadic_extinction (Nat.succ_pos (2*n)) hδ hA hanti hdecay
  intro t d ht hd hle hb
  rw [pow_succ] at hb
  exact (hstep t d (d^(2*n)) ht hd (by positivity) hb).trans (hsmall d hd hle)


/-- Uniform smallness at one level implies extinction within a prescribed
increase in the level. This permits comparison with an entire family of
approximating potentials. -/
theorem uniform_extinction {n : ℕ} (hn : 0 < n) {C H ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ A : ℝ → ℝ, (∀ s : ℝ, 0 < s → 0 ≤ A s) →
      AntitoneOn A (Set.Ioi 0) →
      (∀ s d m : ℝ, 0 < s → 0 < d → 0 < m → A s ≤ m →
        A (s+2*d) ≤ C * Real.exp (H - (n:ℝ)*d / m ^ (1/(n:ℝ)))) →
      A ε ≤ σ → A (2*ε) = 0 := by
  let k := 2*n
  have hk : 0 < k := by unfold k; omega
  obtain ⟨r,hr,hsmall⟩ := small_steps hn hC H k
  let δ := min r (ε/4)
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ^k,by positivity,?_⟩
  intro A hA hanti hstep hstart
  have hnext (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (hdl : d ≤ δ) (h : A s ≤ d^k) :
      A (s+2*d) ≤ (d/2)^k := by
    apply le_trans (hstep s d _ hs hd (pow_pos hd k) h)
    refine le_trans ?_ (hsmall d hd (hdl.trans (min_le_left _ _)))
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (half_le_self (by positivity)) hd.le)
      (by positivity)
  have hzero : A (ε + 4*δ) = 0 := by
    let T := ε + 4*δ
    let d := fun j : ℕ => δ*(1/2:ℝ)^j
    have hT : 0 < T := by unfold T; positivity
    have hd (j : ℕ) : 0 < d j := by unfold d; positivity
    have hd' (j : ℕ) : d j ≤ δ :=
      mul_le_of_le_one_right hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
    have htj (j : ℕ) : 0 < T - 4*d j := by unfold T; linarith [hd' j]
    have hsucc (j : ℕ) : d (j+1) = d j / 2 := by unfold d; rw [pow_succ]; ring
    have hbound (j : ℕ) : A (T - 4*d j) ≤ (d j)^k := by
      induction j with
      | zero => simpa [T,d] using hstart
      | succ j ih =>
        rw [hsucc, show T - 4*(d j/2) = T - 4*d j + 2*d j by ring]
        exact hnext _ _ (htj j) (hd j) (hd' j) ih
    have hdlim : Tendsto d atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul δ
    have hlim := hdlim.pow k
    rw [zero_pow hk.ne'] at hlim
    refine le_antisymm (ge_of_tendsto' hlim fun j => ?_) (hA T hT)
    exact (hanti (Set.mem_Ioi.mpr (htj j)) (Set.mem_Ioi.mpr hT)
      (sub_le_self T (by positivity))).trans (hbound j)
  apply le_antisymm _ (hA _ (by positivity))
  apply le_trans _ hzero.le
  apply hanti (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  linarith [show δ ≤ ε/4 from min_le_right _ _]

end CriticalMT
