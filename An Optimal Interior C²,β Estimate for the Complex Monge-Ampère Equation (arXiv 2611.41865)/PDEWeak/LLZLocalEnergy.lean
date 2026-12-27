import PDEWeak.LLZCutoff

/-!
# The local estimate for the trace energy

At an interior maximum of the weighted squared norm plus a multiple
of the trace, the differential inequality forces the trace energy to
vanish. On the outer sphere the weight itself vanishes. The resulting
constant has polynomial dependence on the two trace bounds.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

open Metric

variable {u : E n → ℝ} {x : E n} {c M : ℝ}

theorem S_nonneg (hp : (complexHessian u x).PosDef) : 0 ≤ S u x :=
  pair_nonneg hp (slice (Γ u) x)

theorem Q_nonneg (hp : (complexHessian u x).PosDef) : 0 ≤ Q u x := by
  rw [Q_eq_gram hp]
  exact Finset.sum_nonneg fun _ _ => gram_nonneg hp _

theorem S_bound (hp : (complexHessian u x).PosDef) :
    S u x ≤ ((complexHessian u x)⁻¹).trace.re * Q u x := by
  rw [Q_eq_gram hp]
  exact contract_trace hp.inv (gram_positive hp (slice (Γ u) x))

theorem Q_bound [NeZero n] (hp : (complexHessian u x).PosDef) :
    Q u x ≤ trG u x * S u x := by
  rw [Q_eq_gram hp]
  exact gram_ratio hp (slice (Γ u) x)

def auxiliary (u : E n → ℝ) (M : ℝ) (x : E n) :=
  localized u x - (-(9*M^2)) * trG u x

theorem smooth_auxiliary (h : ContDiff ℝ ∞ u) (hp : (complexHessian u x).PosDef) (M : ℝ) :
    ContDiffAt ℝ ∞ (auxiliary u M) x :=
  (((weight_smooth n).contDiffAt.pow 2).mul (smooth_S h hp)).sub
    (contDiffAt_const.mul (contDiff_complexHessian_trace_real h).contDiffAt)

private theorem at_maximum (h : ContDiff ℝ ∞ u) (hM : 1 ≤ M)
    (hp : ∀ y ∈ ball 0 (1/4), (complexHessian u y).PosDef)
    (hd : ∀ y ∈ ball 0 (1/4), (complexHessian u y).det.re = c)
    (hx : x ∈ ball 0 (1/8)) (ht : ((complexHessian u x)⁻¹).trace.re ≤ M)
    (hm : IsLocalMax (auxiliary u M) x) : S u x = 0 := by
  have hx' : x ∈ ball 0 (1/4) := ball_subset_ball (by norm_num) hx
  have hg := hp x hx'
  have hM0 := one_pos.trans_le hM
  have hl := complexLaplacian_nonpos_of_isLocalMax hg (smooth_auxiliary h hg M) hm
  have ht' : ContDiffAt ℝ ∞ (trG u) x := (contDiff_complexHessian_trace_real h).contDiffAt
  have hw : ContDiffAt ℝ ∞ (localized u) x :=
    ((weight_smooth n).contDiffAt.pow 2).mul (smooth_S h hg)
  unfold auxiliary at hl
  rw [complexLaplacian_sub_at u hw (contDiffAt_const.mul ht'),
    complexLaplacian_const_mul_at u ht', Q_eq_lap h isOpen_ball hp hd hx'] at hl
  have he := differential_inequality h isOpen_ball hp hd hx'
    ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))
  have hq := Q_nonneg hg
  have hs := S_nonneg hg
  have hle := (S_bound hg).trans (mul_le_mul_of_nonneg_right ht hq)
  have hq0 : Q u x = 0 := by
    have hst := mul_le_mul_of_nonneg_right ht hs
    have hsq := mul_le_mul_of_nonneg_left hle hM0.le
    by_contra hne
    have hpos := mul_pos (sq_pos_of_pos hM0) (lt_of_le_of_ne hq (Ne.symm hne))
    linarith only [hl,he,hst,hsq,hpos]
  rw [hq0,mul_zero] at hle
  exact le_antisymm hle hs

theorem local_energy (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M b : ℝ, 1 ≤ M → ∀ u : E n → ℝ, ContDiff ℝ ∞ u →
      (∀ x ∈ ball 0 (1/4), (complexHessian u x).PosDef ∧ (complexHessian u x).det.re = b) →
      (∀ x ∈ closedBall 0 (1/8), (complexHessian u x).trace.re ≤ M ∧
        ((complexHessian u x)⁻¹).trace.re ≤ M) →
      ∀ x ∈ closedBall 0 (1/16), Q u x ≤ C*M^4 := by
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨90000,by norm_num,?_⟩
  intro M b hM u h hp ht x hx
  have hM0 := one_pos.trans_le hM
  have hi : closedBall (0:E n) (1/8) ⊆ ball 0 (1/4) := closedBall_subset_ball (by norm_num)
  have hi' : x ∈ closedBall 0 (1/8) := closedBall_subset_closedBall (by norm_num) hx
  have hg := (hp x (hi hi')).1
  have hc : ContinuousOn (auxiliary u M) (closedBall 0 (1/8)) :=
    fun z hz => (smooth_auxiliary h (hp z (hi hz)).1 M).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall (0:E n) (1/8)).exists_isMaxOn ⟨x,hi'⟩ hc
  have hzero : localized u y = 0 := by
    unfold localized
    rcases (mem_closedBall_zero_iff.mp hy).eq_or_lt with heq|hy'
    · simp [weight,heq]
    have hyb := mem_ball_zero_iff.mpr hy'
    rw [at_maximum h hM (fun z hz => (hp z hz).1) (fun z hz => (hp z hz).2)
      hyb (ht y hy).2 (hm.isLocalMax (closedBall_mem_nhds_of_mem hyb)),mul_zero]
  have hxy : auxiliary u M x ≤ auxiliary u M y := hm hi'
  have hty : trG u y ≤ M := (ht y hy).1
  have htx : 0 ≤ trG u x := (dirichlet_posDef_trace_re_pos hg).le
  unfold auxiliary at hxy
  rw [hzero] at hxy
  have hw : 1/100 ≤ weight x := by
    have hnorm := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
    unfold weight
    linarith only [hnorm]
  have hlow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hw 2) (S_nonneg hg)
  have hs : S u x ≤ 90000*M^3 := by
    unfold localized at hxy
    linarith only [hlow,hxy,mul_le_mul_of_nonneg_left hty (sq_nonneg M),
      mul_nonneg (sq_nonneg M) htx]
  exact (Q_bound hg).trans ((mul_le_mul (ht x hi').1 hs (S_nonneg hg) hM0.le).trans_eq
    (by ring))

end PDEWeak.Calabi
