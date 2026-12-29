import CheegerColding.BishopGromov
import CheegerColding.FluxCut

/-!
# Nullity of spheres and integrals of radial ball weights
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [ProperSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {V : ℝ → ℝ}

theorem RelativeVolumeComparison.closedBall_measure (h : RelativeVolumeComparison μ V)
    (hc : Continuous V) (hp : ∀ r, 0 < r → 0 < V r) (x : Y) {s : ℝ} (hs : 0 < s) :
    μ (closedBall x s) = μ (ball x s) := by
  refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
  apply (ENNReal.toReal_le_toReal (isCompact_closedBall _ _).measure_lt_top.ne
    measure_ball_lt_top.ne).mp
  apply le_of_mul_le_mul_right _ (hp s hs)
  have ht := (hc.tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((ht.const_mul (μ.real (ball x s))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hst : s < t := ht
  exact (mul_le_mul_of_nonneg_right (measureReal_mono (closedBall_subset_ball hst)
    measure_ball_lt_top.ne) (hp s hs).le).trans (h x hs hst.le)

theorem RelativeVolumeComparison.sphere_measure [BorelSpace Y]
    (h : RelativeVolumeComparison μ V) (hc : Continuous V) (hp : ∀ r, 0 < r → 0 < V r)
    (x : Y) {s : ℝ} (hs : 0 < s) : μ (sphere x s) = 0 := by
  rw [← closedBall_sdiff_ball,measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne,h.closedBall_measure hc hp x hs,tsub_self]

omit [ProperSpace Y] [MeasurableSpace Y] in
theorem ballWeight_eq_indicator (n : ℕ) (s : ℝ) (x : Y) :
    (fun y => ballWeight n s (dist x y)) = (ball x s).indicator (fun _ => (s^n)⁻¹) := by
  ext y
  simp only [ballWeight,indicator,mem_ball,dist_comm x y]

variable [BorelSpace Y]

theorem integrable_ballWeight (n : ℕ) (s : ℝ) (x : Y) :
    Integrable (fun y => ballWeight n s (dist x y)) μ := by
  rw [ballWeight_eq_indicator]
  exact (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

omit [ProperSpace Y] [IsFiniteMeasureOnCompacts μ] in
theorem integral_ballWeight (n : ℕ) (x : Y) {r s : ℝ} (hrs : r ≤ s) :
    (∫ y in ball x s, ballWeight n r (dist x y) ∂μ) = μ.real (ball x r) / r^n := by
  rw [ballWeight_eq_indicator,integral_indicator measurableSet_ball,setIntegral_const,
    Measure.real,Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr (ball_subset_ball hrs),smul_eq_mul,div_eq_mul_inv]
  rfl

omit [ProperSpace Y] in
theorem RicciModel.sphere_null {m : ℕ} {k : ℝ} (M : RicciModel m k Y)
    (x : Y) {s : ℝ} (hs : 0 < s) : M.volume (sphere x s) = 0 := by
  let _ := M.proper
  exact (M.bishop_gromov le_rfl).sphere_measure (continuous_modelVolume _ _)
    (fun _ ha => modelVolume_pos (by omega) (sq_nonneg k) ha) x hs

end CheegerColding
