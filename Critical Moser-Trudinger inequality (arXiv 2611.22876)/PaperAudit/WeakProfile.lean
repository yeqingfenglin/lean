import WeakBase

/-!
# Comparing with a Liouville profile at the centre of the disc

The profile is normalized at the centre instead of the boundary. Its
coefficient is chosen so that it solves the same local equation. Uniform
approximation then gives a linear estimate for the Laplacian of the difference.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KEBall InnerProductSpace Metric Set
open scoped ContDiff Laplacian

namespace PaperAudit.Disc

private theorem exp_le_tangent (a b : ℝ) :
    Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
  have h := Real.add_one_le_exp (b - a)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

private theorem exp_neg_diff {a b M : ℝ}
    (ha : Real.exp (-a) ≤ M) (hb : Real.exp (-b) ≤ M) :
    |Real.exp (-a) - Real.exp (-b)| ≤ M * |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact (exp_le_tangent (-a) (-b)).trans
      (by rw [show -a - -b = -(a - b) by ring]
          exact mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr (sub_nonpos.mpr h)))
  · rw [abs_sub_comm (Real.exp (-a)),abs_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (exp_le_tangent (-b) (-a)).trans
      (by rw [show -b - -a = a - b by ring]
          exact mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h))

variable {μ : ℝ} {u : E 1 → ℝ}

theorem ApproxEquation.compare_profile (hu : ApproxEquation μ u) :
    ∃ (b d : ℝ), 0 < b ∧ μ = radialCoefficient 1 b * Real.exp d ∧
      ∃ q : E 1 → ℝ, (∀ x, q x = radialPotential 1 b x + d) ∧
        ContDiff ℝ ∞ q ∧ q 0 = u 0 ∧
        ∀ x ∈ unitBall 1, Δ q x = 4 * μ * Real.exp (-q x) := by
  let b := μ * Real.exp (-u 0) / 2
  have hμ := hu.positive
  have hb : 0 < b := by unfold b; positivity
  let d := u 0 - radialPotential 1 b 0
  have hc : μ = radialCoefficient 1 b * Real.exp d := by
    have hz : radialPotential 1 b 0 = -(2 * Real.log (1 + b)) := by
      simp only [radialPotential, Nat.cast_one, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, one_div, Real.log_inv, mul_neg]
      <;> ring
    have hd : Real.exp d = Real.exp (u 0) * (1 + b)^2 := by
      unfold d
      rw [hz, sub_neg_eq_add, Real.exp_add, two_mul (Real.log (1+b)), Real.exp_add,
        Real.exp_log (show 0 < 1 + b by positivity), sq (1 + b)]
    rw [hd, radialCoefficient]
    norm_num
    field_simp
    unfold b
    rw [Real.exp_neg]
    field_simp
    <;> ring
  let q := radialPotential 1 b + fun _ => d
  have hr := smooth_radialPotential 1 hb
  refine ⟨b,d,hb,hc,q,fun _ => rfl,hr.add contDiff_const,by simp [q,d],?_⟩
  intro x hx
  have hd := BrezisMerle.complexHessian_det_re_eq_laplacian_div_four
    (hr.contDiffAt (x := x))
  rw [(radial_isSolution 1 hb).2.2.2.1 x hx, ← Complex.ofReal_mul, Complex.ofReal_re] at hd
  have ht : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  unfold q
  rw [((hr.of_le ht).contDiffAt (x:=x)).laplacian_add
    (contDiffAt_const (c:=d)), laplacian_const, Pi.zero_apply, add_zero, Pi.add_apply,
    neg_add, Real.exp_add, Real.exp_neg d, hc]
  field_simp
  <;> linarith

theorem ApproxEquation.difference (hu : ApproxEquation μ u)
    {q : E 1 → ℝ} (hq : ContDiff ℝ ∞ q)
    (he : ∀ x ∈ unitBall 1, Δ q x = 4 * μ * Real.exp (-q x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p : E 1 → ℝ, ContDiff ℝ ∞ p ∧
        (∀ x ∈ closedUnitBall 1, |p x - (u - q) x| ≤ ε) ∧
        ∀ x ∈ unitBall 1, |Δ p x| ≤ K * |(u - q) x| + ε := by
  let F (x : E 1) := Real.exp (-u x) + Real.exp (-q x)
  have hf : Continuous F := hu.cont.neg.rexp.add hq.continuous.neg.rexp
  obtain ⟨z,_,hm⟩ := (isCompact_closedBall (0 : E 1) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hf.continuousOn
  have hz : 0 < F z := by unfold F; positivity
  have hμ := hu.positive
  refine ⟨4 * μ * F z, by positivity, ?_⟩
  intro ε hε
  obtain ⟨v,hv,hc,ha⟩ := hu.approx ε hε
  refine ⟨v-q,hv.sub hq,?_,?_⟩
  · intro x hx
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using hc x hx
  intro x hx
  have ht : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hb : F x ≤ F z := hm (ball_subset_closedBall hx)
  have hu' : Real.exp (-u x) ≤ F z := (le_add_of_nonneg_right (Real.exp_pos _).le).trans hb
  have hq' : Real.exp (-q x) ≤ F z := (le_add_of_nonneg_left (Real.exp_pos _).le).trans hb
  rw [(hv.of_le ht).contDiffAt.laplacian_sub (hq.of_le ht).contDiffAt, he x hx,Pi.sub_apply]
  calc
    _ ≤ |Δ v x - 4 * μ * Real.exp (-u x)| +
        |4 * μ * Real.exp (-u x) - 4 * μ * Real.exp (-q x)| := abs_sub_le _ _ _
    _ ≤ ε + 4 * μ * (F z * |u x - q x|) := by
      rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 4 * μ by positivity)]
      exact add_le_add (ha x hx)
        (mul_le_mul_of_nonneg_left (exp_neg_diff hu' hq') (by positivity))
    _ = _ := by ring

end PaperAudit.Disc
