import CriticalMT.Ball
import CriticalMT.Relative
import CriticalMT.DiscScalar
import CriticalMT.DiscCross
import CriticalMT.DiscWeak

/-! # Endpoint in complex dimension one -/
set_option autoImplicit false

open MeasureTheory Set KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

/-- The weak-type substitute for the logarithmic inequality on the disc. -/
theorem disc_volume : VolumeBound 1 1 := by
  intro S hS u hu hc b M hb hsub hE r _hr
  rw [Measure.restrict_apply hS, Nat.cast_one]
  apply disc_scalar hb
  intro s hs
  obtain ⟨p, hp, _, hup, hpS, hmass, _, _⟩ :=
    exists_relative_obstacle (n := 1) (by decide) hu hc hs.1 hs.2
  let μ := topMeasure hp.locallyBoundedPsh
  let : IsFiniteMeasure μ := ⟨hp.finiteMass⟩
  have hm := mass_from_cross μ hs.1 (hmass.mono fun _ hx => hx.2)
    (boundedEnergy_lt_top hu).ne (disc_cross hu hp hup)
  refine ⟨(μ univ).toReal, ENNReal.toReal_nonneg, hm.trans hE, ?_⟩
  intro t ht ht'
  have hm' : μ univ ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    exact ENNReal.ofReal_le_ofReal ht'
  apply disc_weak hp ht hm' (hS.inter Metric.isOpen_ball.measurableSet) inter_subset_right
  intro x hx
  apply hpS _ (ball_coordinates hx.2)
  linarith [hsub x hx.2 hx.1]

theorem critical_disc {u : ComplexModel 1 → EReal}
    (hu : IsE1 (complexUnitBall 1) u) (hE : energy hu ≤ 1) :
    criticalIntegral (1:ℝ) u ≤ ENNReal.ofReal (criticalConstant 1 * Real.exp 1) := by
  have h := critical_of_volume (by decide) (zero_le_one : (0:ℝ) ≤ 1)
    disc_volume hu hE
  simpa only [Nat.cast_one] using h

end CriticalMT

