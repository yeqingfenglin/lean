import CriticalMT.Mass
import CriticalMT.CapacityFinite
import CriticalMT.CapacityLimit
import CriticalMT.CapacityObstacle

/-!
# The volume–capacity estimate for compact subsets of the ball

It suffices to impose the obstacle almost everywhere for volume on K.
The resulting extremal function is itself an admissible test for the
ordinary Bedford–Taylor capacity. We need only the upper bound for its
mass, not an identification with the classical relative extremal function.
-/

set_option autoImplicit false

open MeasureTheory Set KEBall KEBall.BedfordTaylor KEBall.Cegrell
open KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

variable {n : ℕ} {K : Set (ComplexModel n)}

/-- Capacity for the manuscript convention ddᶜ = i∂∂̄ on compact subsets. -/
noncomputable def paperCapacity (K : Set (ComplexModel n)) : ℝ :=
  (2 * Real.pi) ^ n * (ballCapacity K).toReal

theorem ballVolume_le_capacity (hK : MeasurableSet K) (hKB : K ⊆ complexUnitBall n) :
    ballVolume K ≤ ballCapacity K := by
  have hb (x) (hx : x ∈ complexUnitBall n) : -1 ≤ ballQuadratic n x ∧ ballQuadratic n x ≤ 0 :=
    ⟨by unfold ballQuadratic; linarith [sq_nonneg ‖x‖], (ballQuadratic_neg n hx).le⟩
  refine le_trans ?_ (le_ballCapacity (ballQuadratic_isE0 n).locallyBoundedPsh hb)
  have heq : topMeasure (ballQuadratic_isE0 n).locallyBoundedPsh =
      ENNReal.ofReal ((n.factorial : ℝ) / Real.pi ^ n) •
        (volume : Measure (ComplexModel n)).restrict (complexUnitBall n) :=
    (topMeasure_add_const (isLocallyBoundedPshOn_of_isSmoothPshOn (smoothPsh_norm_sq n))
      (-1)).trans (topMeasure_norm_sq n)
  rw [heq, ballVolume_eq hK, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hK,
    inter_eq_left.mpr hKB]

/-- Zero capacity is handled separately to avoid real division by zero. -/
theorem volume_capacity_of_log (hn : 0 < n) (hlog : 2 ≤ n → LogBound n)
    (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n) :
    (ballVolume K).toReal ≤
      if paperCapacity K = 0 then 0
      else Real.exp (harmonicConstant n - 2 * Real.pi * n / paperCapacity K ^ (1 / (n:ℝ))) := by
  have hfin := ballCapacity_lt_top hn hK hKB
  by_cases h0 : ballCapacity K = 0
  · have hz := nonpos_iff_eq_zero.mp ((ballVolume_le_capacity hK.measurableSet hKB).trans_eq h0)
    simp [hz, paperCapacity, h0]
  have hm : 0 < (ballCapacity K).toReal := ENNReal.toReal_pos h0 hfin.ne
  have hpos : 0 < paperCapacity K := by unfold paperCapacity; positivity
  rw [if_neg hpos.ne']
  obtain ⟨p, hp, hb, hsub, hg⟩ :=
    exists_ae_capacity_envelope hKB (by exact measure_ball_lt_top)
  obtain ⟨hp0, hsupport⟩ := ae_capacity_envelope_properties hn hK hKB hp hb hsub hg
  have hmass : topMeasure hp univ ≤ ENNReal.ofReal (ballCapacity K).toReal := by
    rw [ENNReal.ofReal_toReal hfin.ne]
    refine le_trans ?_ (le_ballCapacity hp hb)
    exact (congrArg (fun μ : Measure (ComplexModel n) => μ univ)
      (Measure.restrict_eq_self_of_ae_mem hsupport).symm).le.trans_eq
        (Measure.restrict_apply_univ K)
  have h := sublevel_volume_of_mass hn hlog le_rfl hp0 zero_lt_one hm hmass
    hK.measurableSet hKB hsub
  have hr : ((2 * Real.pi) ^ n : ℝ) ^ (1 / (n : ℝ)) = 2 * Real.pi := by
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  rw [paperCapacity, Real.mul_rpow (by positivity) hm.le, hr,
    mul_div_mul_left _ _ (by positivity : (2:ℝ) * Real.pi ≠ 0)]
  simpa only [mul_one] using h

end CriticalMT

