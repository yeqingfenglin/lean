import PDEWeak.RoughLocal
import InteriorCMA.OriginalData

/-!
# Mass and mean bounds in the rescaled contact charts

The change of variables contributes the inverse Jacobian in real
dimension (2n). Nonnegativity allows extension from the image of the
chart to the full ball. The same factor bounds the rescaled mean.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric Set MeasureTheory InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact
open BTScale
variable {n : ℕ} {p o : ComplexModel n} {g : ComplexModel n → ℝ} {a I : ℝ}
local notation "X" => ComplexModel n

/-- The mass on the rescaled ball is bounded by the original mass times
the inverse Jacobian. -/
theorem mass_zoom [NeZero n] (ha : 0 < a) (hp : p ∈ ball o (2-2*a))
    (hg : IntegrableOn g (ball o 2) volume)
    (hgn : ∀ᵐ x ∂volume.restrict (ball o 2), 0 ≤ g x)
    (hI : (∫ z in ball o 2, g z) ≤ I) :
    (∫ z in ball (0:X) 2, pull p a g z) ≤ (a⁻¹)^(2*n)*I := by
  let e := chart p ha
  let V := interiorBall (0:X)
  have hm : MapsTo e (ball 0 2) (ball o 2) := fun _ hz =>
    chart_inside hp (zoom_mem p ha hz)
  have hi : (domain e V : Set X) ⊆ ball o 2 := hm.image_subset
  have hsub := (setIntegral_mono_set hg hgn hi.eventuallyLE).trans hI
  change (∫ z in (V : Set X), g (e z)) ≤ _
  rw [← e.measurableEmbedding.integral_map, map_volume, integral_smul_measure,
    smul_eq_mul, factor, ENNReal.toReal_ofReal (by positivity), inv_pow]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- The factors for the half-scale and quarter-scale charts are respectively
2^(2*n) and 4^(2*n), since both averages use balls of radius two. -/
theorem mean_zoom [NeZero n] (ha : 0 < a) (hp : p ∈ ball o (2-2*a))
    (hg : IntegrableOn g (ball o 2) volume)
    (hgn : ∀ᵐ x ∂volume.restrict (ball o 2), 0 ≤ g x)
    (hI : (⨍ z in ball o 2, g z) ≤ I) :
    (⨍ z in ball (0:X) 2, pull p a g z) ≤ (a⁻¹)^(2*n)*I := by
  have hvol : 0 < volume.real (ball o 2) := ENNReal.toReal_pos
    (measure_ball_pos volume o (by norm_num : (0:ℝ) < 2)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol] at hI
  rw [setAverage_eq, smul_eq_mul, ← Measure.addHaar_real_ball_center volume o 2,
    inv_mul_le_iff₀ hvol, mul_left_comm]
  exact mass_zoom ha hp hg hgn hI

end PDEWeak.RoughContact
