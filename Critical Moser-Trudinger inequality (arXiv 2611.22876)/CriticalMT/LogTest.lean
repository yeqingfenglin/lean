import CriticalMT.Testing
import CriticalMT.Definitions
import KEBall.CegrellBoundedEnergy

/-! # The logarithmic inequality as a test for the volumes of sublevel sets -/

set_option autoImplicit false

open MeasureTheory Set KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

variable {n : ℕ}

/-- The upstream result needed in each dimension, with the original
logarithmic coefficient. -/
def LogBound (n : ℕ) : Prop :=
  ∀ {u : ComplexModel n → EReal} (hu : IsE1 (complexUnitBall n) u),
    exponentialIntegral 1 u < ⊤ ∧
      Real.log (exponentialIntegral 1 u).toReal ≤
        energyCoefficient n * (energy hu).toReal + harmonicConstant n

theorem ball_coordinates {x : E n} (hx : x ∈ unitBall n) :
    complexCoordinates n x ∈ complexUnitBall n := by
  change x ∈ (complexCoordinates n) ⁻¹' (complexUnitBall n : Set (ComplexModel n))
  rwa [preimage_complexUnitBall]

theorem test_sublevel (hn : 0 < n) (hlog : LogBound n)
    {s : Set (E n)} (hs : MeasurableSet s)
    {w : ComplexModel n → ℝ} (hw : IsE0 (complexUnitBall n) w)
    {b M : ℝ} (hb : ∀ x ∈ unitBall n, x ∈ s → b ≤ -w (complexCoordinates n x))
    (he : (boundedEnergy hw).toReal ≤ M) (r : ℝ) (hr : 0 < r) :
    ((volume0 n).restrict (unitBall n) s).toReal ≤
      Real.exp (harmonicConstant n + r^(n+1)*M - ((n:ℝ)+1)*r*b) := by
  let c := ((n:ℝ)+1)*r
  have hc : 0 < c := by unfold c; positivity
  let hz := hw.const_mul hc
  let z : ComplexModel n → EReal := fun x => ((c * w x : ℝ) : EReal)
  have hze : IsE1 (complexUnitBall n) z := hz.isE1
  obtain ⟨hf, hl⟩ := hlog hze
  have hp := exponentialIntegral_ge_one hn hze (zero_le_one : (0 : ℝ) ≤ 1)
  apply volume_test _ hs _ hf hp
  · refine hl.trans ?_
    have hEq : energy hze = ENNReal.ofReal (c^(n+1)) * boundedEnergy hw :=
      (energy_eq_boundedEnergy hn hz).trans (boundedEnergy_const_mul hw hc)
    rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      add_comm (harmonicConstant n)]
    exact add_le_add (test_scale (n := n) hr he) le_rfl
  · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall n))] with x hx
    intro hxs
    change ENNReal.ofReal (Real.exp (c*b)) ≤ finiteEnergyWeight z x ^ (1 : ℝ)
    rw [ENNReal.rpow_one, finiteEnergyWeight, if_pos hx]
    unfold z
    rw [expNeg_coe, ← mul_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hb x hx hxs) hc.le))

/-- Energy saved by cutting off the potential below the level. -/
theorem truncation_saving (hn : 0 < n) {u : ComplexModel n → ℝ}
    (hu : IsE0 (complexUnitBall n) u) (hE : boundedEnergy hu ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    let T := ∫⁻ x, ENNReal.ofReal (-u x - s) ∂topMeasure hu.locallyBoundedPsh
    T ≠ ⊤ ∧
      (boundedEnergy (hu.truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr hs))).toReal
        ≤ 1 - T.toReal := by
  let hp := hu.truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr hs)
  have hμ : ∀ᵐ x ∂topMeasure hu.locallyBoundedPsh, x ∈ complexUnitBall n := by
    rw [ae_iff]; exact topMeasure_compl hu.locallyBoundedPsh
  have ht := tail_split _ (hu.integrable_against_topMeasure hu).aemeasurable
    (hμ.mono (hu.nonpositive_unitBall hn)) hs.le
  apply first_test_energy
  exact (add_le_add (boundedEnergy_le_crossEnergy hn hu hp (fun _ _ => le_max_left _ _))
    le_rfl).trans (ht.le.trans hE)

end CriticalMT
