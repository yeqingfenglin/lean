import KEBall.SphereFlux
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The normalized disc integral as the mean of its ray integrals -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open KEBall Filter MeasureTheory Metric Set
open scoped ENNReal

namespace PaperAudit

private theorem disc_ray_integral (f : E 1 → ℝ) (θ : Sphere 1) :
    2 * (∫ r : Ioi (0 : ℝ), (unitBall 1).indicator f (r.val • θ.val)
        ∂Measure.volumeIoiPow (2 * 1 - 1)) =
      ∫ r in (0 : ℝ)..1, 2 * r * f (r • θ.val) := by
  rw [integral_volumeIoiPow 1 (fun r => (unitBall 1).indicator f (r • θ.val)),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  have hn : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hset : Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 := rfl
  rw [← hset, ← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  have h : r • θ.val ∈ unitBall 1 ↔ r < 1 := by
    rw [unitBall, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < r from hr), hn, mul_one]
  by_cases hlt : r < 1
  · simp only [indicator_of_mem (h.mpr hlt), indicator_of_mem (mem_Iio.mpr hlt), pow_one, mul_assoc]
  · rw [indicator_of_notMem (mt h.mp hlt), indicator_of_notMem (mt mem_Iio.mp hlt)]
    ring

theorem ray_average {f : E 1 → ℝ} (hf : Continuous f) :
    Integrable (fun θ : Sphere 1 => ∫ r in (0 : ℝ)..1, 2*r*f (r • θ.val)) (sphere0 1) ∧
    (∫ x in unitBall 1, f x ∂volume0 1) =
      ∫ θ : Sphere 1, (∫ r in (0 : ℝ)..1, 2*r*f (r • θ.val)) ∂sphere0 1 := by
  have hmeas : MeasurableSet (unitBall 1) := measurableSet_ball
  have hi : Integrable ((unitBall 1).indicator f) volume :=
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall).integrable_indicator hmeas
  have hp : Integrable (fun p : Sphere 1 × Ioi (0 : ℝ) =>
      (unitBall 1).indicator f (p.2.val • p.1.val))
      ((sphere0 1).prod (Measure.volumeIoiPow (2 * 1 - 1))) := by
    rw [sphere0_eq_explicit_smul 1 (by decide), Measure.prod_smul_left]
    exact (integrable_polar 1 hi).smul_measure ENNReal.ofReal_ne_top
  constructor
  · simp_rw [← disc_ray_integral f]
    exact hp.integral_prod_left.const_mul 2
  · rw [← integral_indicator hmeas, integral_volume0_polar 1 (by decide),
      integral_prod _ hp, Nat.cast_one, mul_one, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (disc_ray_integral f))

end PaperAudit

#print axioms PaperAudit.ray_average
