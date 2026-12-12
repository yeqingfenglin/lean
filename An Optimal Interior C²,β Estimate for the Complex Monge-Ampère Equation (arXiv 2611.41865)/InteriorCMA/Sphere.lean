import InteriorCMA.Green
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical means in (2.4)

We integrate antipodal pairs, so that the affine part cancels pointwise.
The measure is the polar measure induced by Lebesgue measure.
-/
set_option autoImplicit false
noncomputable section
open Metric Set MeasureTheory
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def sphereMean (u : E → ℝ) (s : ℝ) (x : E) : ℝ :=
  ⨍ y : sphere (0:E) 1, (u (x+s • (y:E)) + u (x-s • (y:E))) / 2
    ∂(volume : Measure E).toSphere

variable {u : E → ℝ} {x : E} {K α t : ℝ}

/-- The gradient Hölder condition yields an upper bound for the spherical
error. The estimate controls the trace through the identity in (2.4). -/
theorem sphere_taylor_upper [Nontrivial E] (hu : Continuous u) (ht : 0 < t)
    (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hd : ∀ z ∈ closedBall x t, DifferentiableAt ℝ u z)
    (hh : ∀ z ∈ closedBall x t, ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ K * dist z x ^ α) :
    sphereMean u t x - u x ≤ K*t^(1+α) := by
  let F (y : sphere (0:E) 1) := (u (x+t • (y:E)) + u (x-t • (y:E))) / 2
  have hF : Continuous F := by unfold F; fun_prop
  have hi : Integrable F (volume : Measure E).toSphere :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨y,hy⟩ := exists_average_le (Measure.toSphere_ne_zero _) hi
  have hnorm (z) (hz : z ∈ closedBall x t) :
      ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ K*t^α :=
    (hh z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hz) hα) hK)
  have hrem (v : E) (hv : ‖v‖ = t) :
      u (x+v) - u x - fderiv ℝ u x v ≤ K*t^(1+α) := by
    have hxv : x+v ∈ closedBall x t := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]
    have h := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
      hd hnorm (mem_closedBall_self ht.le) hxv
    rw [add_sub_cancel_left, Real.norm_eq_abs, hv] at h
    rw [Real.rpow_add ht, Real.rpow_one]
    linarith [(le_abs_self _).trans h]
  have hv : ‖t • (y:E)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp y.property, mul_one]
  have hm := hrem (-(t • (y:E))) (by rwa [norm_neg])
  rw [map_neg, ← sub_eq_add_neg] at hm
  change sphereMean u t x ≤ (u (x+t • (y:E)) + u (x-t • (y:E))) / 2 at hy
  linarith [hrem _ hv]

end InteriorCMA
