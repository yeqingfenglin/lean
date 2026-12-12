import CriticalMT.LogTest
import CriticalMT.Truncation
import CriticalMT.Energy
import CriticalMT.Extension

/-! # Critical power-exponential inequality on the complex unit ball -/

set_option autoImplicit false

open MeasureTheory Set KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal ContDiff

namespace CriticalMT

variable {n : ℕ}

/-- Only a weak exponential estimate is used, also on the disc. -/
def VolumeBound (n : ℕ) (H : ℝ) : Prop :=
  ∀ {s : Set (E n)}, MeasurableSet s →
    ∀ {w : ComplexModel n → ℝ} (hw : IsE0 (complexUnitBall n) w), ContinuousOn w (complexUnitBall n) →
      ∀ {b M : ℝ}, 0 < b → (∀ x ∈ unitBall n, x ∈ s → b ≤ -w (complexCoordinates n x)) →
        (boundedEnergy hw).toReal ≤ M → ∀ r : ℝ, 0 < r →
        ((volume0 n).restrict (unitBall n) s).toReal ≤
          Real.exp (H + r^(n+1)*M - ((n:ℝ)+1)*r*b)

theorem volume_of_log (hn : 0 < n) (hlog : LogBound n) : VolumeBound n (harmonicConstant n) :=
  fun {_} hs {_} hw _ {_ _} _ hb he => test_sublevel hn hlog hs hw hb he

variable {H : ℝ}

/-- The same Monge–Ampère tail controls the loss at a higher level. -/
theorem sublevel_estimates (hn : 0 < n) (hvol : VolumeBound n H)
    {u : ComplexModel n → ℝ} (hu : IsE0 (complexUnitBall n) u)
    (hsm : ContDiff ℝ 2 u) (hE : boundedEnergy hu ≤ 1) :
    TwoLevelEstimates n H ((volume0 n).restrict (unitBall n))
      (fun k => {x | height n k ≤ -u (complexCoordinates n x)}) := by
  have hm (k : ℕ) : MeasurableSet {x | height n k ≤ -u (complexCoordinates n x)} :=
    measurableSet_le measurable_const
      (hsm.continuous.comp (complexCoordinates n).continuous).neg.measurable
  intro k hk
  have hs : 0 < height n k := by unfold height levelRoot; positivity
  let T := ∫⁻ x, ENNReal.ofReal (-u x - height n k) ∂topMeasure hu.locallyBoundedPsh
  obtain ⟨hT, hsave⟩ := truncation_saving hn hu hE hs
  refine ⟨T.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · refine hvol (hm k)
      (hu.truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr hs))
      (hsm.continuous.continuousOn.sup continuousOn_const) hs ?_ hsave
    intro x _ hx
    change height n k ≤ -u (complexCoordinates n x) at hx
    change height n k ≤ -max (u (complexCoordinates n x)) (-height n k)
    linarith only [max_le (show u (complexCoordinates n x) ≤ -height n k by linarith) le_rfl]
  · obtain ⟨v, hv, hvc, hvu, hv₂, hgap⟩ := exists_double_obstacle hn hu hsm hs.le
    have hinc := energy_increment hn hv hu hvu hvc hsm.continuous.continuousOn
    have hcharge : (boundedEnergy hv).toReal ≤ 1 + ((n:ℝ)+1)*2^n*T.toReal :=
      test_energy (n := n) hE (hinc.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap bot_le))) hT
    intro l hkl
    have hsl : height n k ≤ height n l := div_le_div_of_nonneg_right
      (levelRoot_strictMono hn hkl).le (levelRoot_nonneg _ _)
    refine hvol (hm l) hv hvc (by linarith : 0 < 2 * height n l - height n k) ?_ hcharge
    intro x hx hxl
    change height n l ≤ -u (complexCoordinates n x) at hxl
    linarith [hv₂ _ (ball_coordinates hx)]

theorem smooth_critical_of_volume (hn : 0 < n) (hH : 0 ≤ H) (hvol : VolumeBound n H)
    {u : ComplexModel n → ℝ} (hu : IsE0 (complexUnitBall n) u)
    (hsm : ContDiff ℝ 2 u) (hE : boundedEnergy hu ≤ 1) :
    criticalIntegral (n:ℝ) (fun x => (u x : EReal)) ≤
      ENNReal.ofReal (criticalConstant n * Real.exp H) := by
  let μ := (volume0 n).restrict (unitBall n)
  have hm : μ univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply_univ, volume0_unitBall n hn]
  let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  apply endpoint_of_sublevels hn hH μ hm.le (fun x => u (complexCoordinates n x)) _
    (sublevel_estimates hn hvol hu hsm hE)
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
    MeasurableSet (unitBall n))] with x hx
  exact hu.nonpositive_unitBall hn _ (ball_coordinates hx)

/-- Endpoint upgrade from the sublevel bound. No symmetry assumption. -/
theorem critical_of_volume (hn : 0 < n) (hH : 0 ≤ H) (hvol : VolumeBound n H)
    {u : ComplexModel n → EReal} (hu : IsE1 (complexUnitBall n) u) (hE : energy hu ≤ 1) :
    criticalIntegral (n:ℝ) u ≤
      ENNReal.ofReal (criticalConstant n * Real.exp H) :=
  criticalIntegral_le_of_smooth_bound hn
    (fun hw hc he => smooth_critical_of_volume hn hH hvol hw
      (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) he) hu hE

theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonicConstant n := by
  unfold harmonicConstant
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem critical_of_log (hn : 0 < n) (hlog : LogBound n)
    {u : ComplexModel n → EReal} (hu : IsE1 (complexUnitBall n) u) (hE : energy hu ≤ 1) :
    criticalIntegral (n:ℝ) u ≤
      ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) :=
  critical_of_volume hn (harmonic_nonneg n) (volume_of_log hn hlog) hu hE

end CriticalMT
