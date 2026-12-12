import KEBall.BrezisMerleDiscGreen

/-! # Superlevel areas of the regularized Green kernel on the disc -/

set_option autoImplicit false

open KEBall KEBall.BrezisMerle MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace CriticalMT

private theorem green_level_subset {a : E 1} (ha : a ∈ unitBall 1)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    {z : E 1 | ‖a - z‖ ^ 2 < q * discGreenDenominator z a} ⊆
      ball (((1 - q) / (1 - q * ‖a‖ ^ 2)) • a) (Real.sqrt q) := by
  have ha₁ : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha₂ : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 1 - ‖a‖ ^ 2 ≤ 1 - q * ‖a‖ ^ 2 :=
    sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg _) hq₁) _
  have hpos := ha₂.trans_le hd
  let d := 1 - q * ‖a‖ ^ 2
  let c := ((1 - q) / d) • a
  intro z hz
  change ‖a - z‖ ^ 2 < q * discGreenDenominator z a at hz
  have heq : d ^ 2 * ‖z - c‖ ^ 2 =
      d * (‖a - z‖ ^ 2 - q * discGreenDenominator z a) + q * (1 - ‖a‖ ^ 2) ^ 2 := by
    unfold c d
    rw [norm_sub_rev z, discGreenDenominator, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hq₁) hpos.le),
      real_inner_smul_left]
    field_simp
    ring
  rw [mem_ball, dist_eq_norm]
  apply Real.lt_sqrt_of_sq_lt
  apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
  change d ^ 2 * ‖z - c‖ ^ 2 < d ^ 2 * q
  rw [heq, mul_comm (d ^ 2)]
  exact (add_lt_of_neg_left _ (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hz))).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₂.le hd 2) hq.le)

/-- The area bound is uniform in the pole and the positive regularization
parameter. The level set here is taken in the entire plane. -/
theorem disc_green_level {a : E 1} (ha : a ∈ unitBall 1) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    volume {z : E 1 | t < -regularizedDiscGreen ε z a} ≤
      ENNReal.ofReal (Real.pi * Real.exp (-t)) := by
  let q := Real.exp (-t)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hsub : {z : E 1 | t < -regularizedDiscGreen ε z a} ⊆
      {z : E 1 | ‖a - z‖ ^ 2 < q * discGreenDenominator z a} := by
    intro z hz
    have hn := add_pos_of_nonneg_of_pos (sq_nonneg ‖a - z‖) hε
    have hd := add_pos_of_nonneg_of_pos (discGreenDenominator_nonneg z a) hε
    have h : regularizedDiscGreen ε z a < -t := lt_neg.mp hz
    have h' := Real.exp_lt_exp.mpr h
    rw [regularizedDiscGreen, Real.exp_sub, Real.exp_log hn, Real.exp_log hd,
      div_lt_iff₀ hd] at h'
    change ‖a - z‖ ^ 2 < q * discGreenDenominator z a
    change ‖a - z‖ ^ 2 + ε < q * (discGreenDenominator z a + ε) at h'
    linarith only [h', mul_le_of_le_one_left hε.le hq₁]
  refine (measure_mono (hsub.trans (green_level_subset ha hq hq₁))).trans_eq ?_
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (finrank_E 1)]
  simp only [finrank_E, mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hq.le, mul_comm,
    ← ENNReal.ofReal_mul Real.pi_pos.le]

end CriticalMT
