import CheegerColding.ChartNull
import CheegerColding.VitaliImage
import CheegerColding.OrdinaryUnique

/-!
# Volume comparison in bi-Lipschitz coordinates

At points with unit densities for both measures, the ratio of the
masses of two corresponding balls tends to the nth power of the
Lipschitz constant. The Vitali estimate then yields the sharp bound
for the entire chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] {S : Set X} {f : X → Y} {n : ℕ} {D : ℝ}
  {μ : Measure X} {ν : Measure Y}

omit [BorelSpace X] [BorelSpace Y] in
theorem scaled_ball_ratio {x : X} {y : Y} (hD : 0 < D)
    (hx : Tendsto (fun r => μ.real (closedBall x r) / (euclideanUnitBallVolume n * r^n))
      (𝓝[>] 0) (𝓝 1))
    (hy : Tendsto (fun r => ν.real (closedBall y r) / (euclideanUnitBallVolume n * r^n))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => ν.real (closedBall y (D*r)) / μ.real (closedBall x r))
      (𝓝[>] 0) (𝓝 (D^n)) := by
  have ht : Tendsto (fun r => D*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using h₀.const_mul D) (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hD hr)
  have hc := ((hy.comp ht).div hx one_ne_zero).const_mul (D^n)
  rw [div_one,mul_one] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hp := euclideanUnitBallVolume_pos n
  change D^n * (ν.real (closedBall y (D*r)) / (euclideanUnitBallVolume n * (D*r)^n) /
    (μ.real (closedBall x r) / (euclideanUnitBallVolume n * r^n))) = _
  rw [mul_pow]
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm (euclideanUnitBallVolume n),
    mul_div_mul_left _ _ (pow_pos hD n).ne',
    div_div_div_cancel_right₀ (mul_pos hp (pow_pos hr' n)).ne']

variable [ProperSpace X] [ProperSpace Y] [μ.Regular] [IsUnifLocDoublingMeasure μ]
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]

theorem BiLipOn.image_volume_le (h : BiLipOn D S f) (hD : 0 < D)
    (hμ : μ ≪ μH[(n:ℝ)]) (hμ' : (μH[(n:ℝ)] : Measure X) ≪ μ)
    (hν : ν ≪ μH[(n:ℝ)]) (hν' : (μH[(n:ℝ)] : Measure Y) ≪ ν)
    (hu : HasUnitDensity n μ) (hv : HasUnitDensity n ν) :
    ν (f '' S) ≤ ENNReal.ofReal (D^n) * μ S := by
  have hp := pow_pos hD n
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] (D^n)) (𝓝 (D^n)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht)
    (Or.inl (ENNReal.ofReal_pos.mpr hp).ne'))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : D^n < a := ha
  have hapos := hp.trans ha'
  apply image_measure_le_of_ball (ENNReal.ofReal_pos.mpr hapos).ne' ENNReal.ofReal_ne_top
    (h.image_null hD.le hμ' hν)
  filter_upwards [hu,h.ae_preimage hD.le hμ hν' hv] with x hx hy hxs
  filter_upwards [self_mem_nhdsWithin,(scaled_ball_ratio hD hx (hy hxs)).eventually
    (gt_mem_nhds ha')] with r hr hratio
  have hb : 0 < μ.real (closedBall x r) :=
    ENNReal.toReal_pos (ne_of_gt ((isOpen_ball.measure_pos μ
      (nonempty_ball.mpr hr)).trans_le (measure_mono ball_subset_closedBall)))
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hle := ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hb).mp hratio).le
  rw [ENNReal.ofReal_mul hapos.le,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne,
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne] at hle
  apply le_trans _ hle
  apply measure_mono
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  exact mem_closedBall.mpr ((h z hz x hxs).1.trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz') hD.le))

end CheegerColding
