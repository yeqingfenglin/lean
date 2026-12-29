import CheegerColding.LocalDoubling
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Measures determined by asymptotic ball mass

Differentiation for a uniformly locally doubling measure identifies a
second absolutely continuous measure with it if their small ball masses
have the same positive leading term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ ν : Measure Y} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [IsUnifLocDoublingMeasure μ]

theorem ae_ball_derivative (μ ν : Measure Y) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] [IsUnifLocDoublingMeasure μ] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 (ν.rnDeriv μ x)) := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ 1
  filter_upwards [v.ae_tendsto_rnDeriv ν] with x hx
  have ht : Tendsto (fun r : ℝ => closedBall x r) (𝓝[>] 0) (v.filterAt x) :=
    IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (K := 1)
      (fun _ => x) (fun r => r) tendsto_id (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_closedBall_self (by rw [one_mul]; exact (mem_Ioi.mp hr).le))
  exact hx.comp ht

theorem eq_of_ball_ratio (hac : ν ≪ μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 1)) : ν = μ := by
  have hd : ν.rnDeriv μ =ᵐ[μ] 1 := by
    filter_upwards [ae_ball_derivative μ ν,h] with x hx hy
    exact tendsto_nhds_unique hx hy
  calc
    ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hac).symm
    _ = μ.withDensity 1 := withDensity_congr_ae hd
    _ = μ := withDensity_one

theorem eq_of_unit_density [μ.IsOpenPosMeasure] {V : ℝ → ℝ}
    (hp : ∀ r : ℝ, 0 < r → 0 < V r) (hac : ν ≪ μ)
    (hμ : ∀ᵐ x ∂μ, Tendsto (fun r => μ.real (closedBall x r) / V r) (𝓝[>] 0) (𝓝 1))
    (hν : ∀ᵐ x ∂μ, Tendsto (fun r => ν.real (closedBall x r) / V r) (𝓝[>] 0) (𝓝 1)) :
    ν = μ := by
  apply eq_of_ball_ratio hac
  filter_upwards [hμ,hν] with x hx hy
  have ht := ENNReal.tendsto_ofReal (hy.div hx one_ne_zero)
  rw [div_one,ENNReal.ofReal_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hpos : 0 < μ.real (closedBall x r) :=
    ENNReal.toReal_pos (ne_of_gt ((isOpen_ball.measure_pos μ
      (nonempty_ball.mpr hr)).trans_le (measure_mono ball_subset_closedBall)))
      (isCompact_closedBall _ _).measure_lt_top.ne
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (hp r hr).ne',ENNReal.ofReal_div_of_pos hpos,
    Measure.real,Measure.real,ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne,
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne]

end CheegerColding
