import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary-distance absorption (Propositions 3.2 and 4.3)

Use closed balls to take maxima and quantify over upper bounds instead of
assuming that a supremum on an open ball is attained.
-/
set_option autoImplicit false
open Metric Set

namespace InteriorCMA

/-- The free parameter in (3.6), written as a reciprocal. -/
noncomputable def absorbFactor (γ : ℝ) : ℝ := (2 * (2 : ℝ) ^ γ)⁻¹

theorem absorbFactor_mem {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < absorbFactor γ ∧ absorbFactor γ < 1 := by
  unfold absorbFactor
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ ?_⟩
  linarith [Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) hγ]

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- (3.1) implies the estimate on the half ball, with an explicit constant.
The proof is independent of the exponent of the smoothing scale. -/
theorem weighted_absorption {o : E} {Q : E → ℝ} {γ B : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B) (hc : ContinuousOn Q (closedBall o 1))
    (hn : ∀ z ∈ closedBall o 1, 0 ≤ Q z)
    (hloc : ∀ p r, 0 < r → r ≤ 1 → closedBall p r ⊆ ball o 1 →
      ∀ M, (∀ z ∈ closedBall p r, Q z ≤ M) →
        Q p ≤ absorbFactor γ * M + r ^ (-γ) * B) :
    ∀ z ∈ closedBall o (1/2), Q z ≤ 2 * (2:ℝ)^γ * 2^γ * B := by
  let ρ (z : E) := 1 - dist z o
  have hρ : Continuous ρ := continuous_const.sub (continuous_id.dist continuous_const)
  have hw : ContinuousOn (fun z => ρ z ^ γ * Q z) (closedBall o 1) :=
    (hρ.continuousOn.rpow_const (fun _ _ => Or.inr hγ.le)).mul hc
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall o 1).exists_isMaxOn
    ⟨o, mem_closedBall_self zero_le_one⟩ hw
  have hρp : 0 ≤ ρ p := sub_nonneg.mpr (mem_closedBall.mp hp)
  have h2 : 0 < (2 : ℝ)^γ := by positivity
  have hmain : ρ p ^ γ * Q p ≤ 2 * 2^γ * B := by
    rcases hρp.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow hγ.ne', zero_mul]
      positivity
    let r := ρ p / 2
    have hr : 0 < r := half_pos hpos
    have hr1 : r ≤ 1 := by
      dsimp [r, ρ]
      linarith [dist_nonneg (x := p) (y := o)]
    have haux (q : E) (hq : q ∈ closedBall p r) : r ≤ ρ q := by
      have hqp := mem_closedBall.mp hq
      dsimp [r, ρ] at *
      linarith [dist_triangle q p o]
    have hsub : closedBall p r ⊆ ball o 1 := fun q hq =>
      mem_ball.mpr (sub_pos.mp (hr.trans_le (haux q hq)))
    have hpow : r ^ γ = ρ p ^ γ / 2 ^ γ := Real.div_rpow hρp (by norm_num) γ
    have hQ (q : E) (hq : q ∈ closedBall p r) : Q q ≤ (2:ℝ)^γ * Q p := by
      have hq' := ball_subset_closedBall (hsub hq)
      have hk : r ^ γ * Q q ≤ ρ p ^ γ * Q p :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le (haux q hq) hγ.le)
          (hn q hq')).trans (hmax hq')
      rw [hpow, div_mul_eq_mul_div, div_le_iff₀ h2, mul_right_comm, mul_comm _ (Q p)] at hk
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hpos γ)
      linarith
    have h := hloc p r hr hr1 hsub _ hQ
    have ha : absorbFactor γ * ((2:ℝ)^γ * Q p) = Q p / 2 := by
      unfold absorbFactor
      field_simp
    rw [ha, Real.rpow_neg hr.le, hpow, inv_div, div_mul_eq_mul_div,
      ← sub_le_iff_le_add', le_div_iff₀ (Real.rpow_pos_of_pos hpos γ)] at h
    linarith
  intro z hz
  have hz' : z ∈ closedBall o 1 := closedBall_subset_closedBall (by norm_num) hz
  have hρz : 1/2 ≤ ρ z := by
    dsimp [ρ]
    linarith [mem_closedBall.mp hz]
  have hzQ : (1/2:ℝ)^γ * Q z ≤ 2 * 2^γ * B :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hρz hγ.le)
      (hn z hz')).trans ((hmax hz').trans hmain)
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ h2] at hzQ
  linarith

end InteriorCMA
