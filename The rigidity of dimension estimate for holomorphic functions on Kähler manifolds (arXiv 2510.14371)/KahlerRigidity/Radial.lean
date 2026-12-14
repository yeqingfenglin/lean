import KahlerRigidity.Complete
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Radial distance asymptotics for the conformal line in §5 -/

noncomputable section
namespace KahlerRigidity.ExampleMetric
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {lam : ℝ} {u : ℝ → ℂ} {v : ℝ → E} {x y : ℂ × E} {l : ℝ}

/-- A smooth radial function whose gradient in the conformal norm is
bounded by lam. Its use avoids differentiation of the norm at zero. -/
def radial (lam : ℝ) (z : ℂ) := (1 + ‖z‖^2) ^ (lam / 2)

private def radialDerivative (lam : ℝ) (u : ℝ → ℂ) (t : ℝ) :=
  (2 * inner ℝ (u t) (deriv u t)) * (lam/2) * (1 + ‖u t‖^2) ^ (lam/2 - 1)

private theorem hasDerivAt_radial (lam : ℝ) (hu : ContDiff ℝ 1 u) (t : ℝ) :
    HasDerivAt (fun s => radial lam (u s)) (radialDerivative lam u t) t := by
  exact (((hu.differentiable one_ne_zero t).hasDerivAt.norm_sq).const_add (1:ℝ)).rpow_const
    (.inl (show 1 + ‖u t‖^2 ≠ 0 by positivity))

private theorem radial_continuous (lam : ℝ) (hu : ContDiff ℝ 1 u) :
    Continuous (radialDerivative lam u) := by
  have h₁ := hu.continuous
  have h₂ := hu.continuous_deriv_one
  unfold radialDerivative
  refine Continuous.mul (by fun_prop) ?_
  exact ((continuous_const (y := (1:ℝ))).add (h₁.norm.pow 2)).rpow_const
    (fun t => .inl (show 1 + ‖u t‖^2 ≠ 0 by positivity))

private theorem radial_le_speed (hl : 0 < lam) (u : ℝ → ℂ) (v : ℝ → E) (t : ℝ) :
    |radialDerivative lam u t| ≤ lam * speed lam u v t := by
  have h : ‖u t‖ ≤ Real.sqrt (1 + ‖u t‖^2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have h' := (abs_real_inner_le_norm (u t) (deriv u t)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hp : 0 < 1 + ‖u t‖^2 := by positivity
  have he : Real.sqrt (1 + ‖u t‖^2) * (1 + ‖u t‖^2) ^ (lam/2 - 1) =
      density lam ‖u t‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, density]
    ring_nf
  have hh : density lam ‖u t‖ * ‖deriv u t‖ ≤ speed lam u v t :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  unfold radialDerivative
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by positivity : 0 < lam / 2), abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hl.le)
  rw [← he]
  have h₀ := mul_le_mul_of_nonneg_right h'
    (show 0 ≤ lam * (1 + ‖u t‖^2) ^ (lam/2 - 1) by positivity)
  linarith only [h₀]

private theorem radial_arc (hl : 0 < lam) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    |radial lam (u 1) - radial lam (u 0)| ≤ lam * length lam u v := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f' := radialDerivative lam u)
    (fun t _ => hasDerivAt_radial lam hu t)
    ((radial_continuous lam hu).intervalIntegrable _ _)
  rw [← he, length, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one
    ((radial_continuous lam hu).abs.intervalIntegrable _ _)
    ((continuous_const.mul (speed_continuous lam hu hv)).intervalIntegrable _ _)
    (fun t _ => radial_le_speed hl u v t)

theorem Walk.radial_bound (hl : 0 < lam) (h : Walk lam x y l) :
    |radial lam y.1 - radial lam x.1| ≤ lam * l := by
  induction h with
  | arc u v hu hv => exact radial_arc hl hu hv
  | reverse _ ih => rw [abs_sub_comm]; exact ih
  | join _ _ ih jh =>
    rw [mul_add, add_comm]
    exact (abs_sub_le ..).trans (add_le_add jh ih)

/-- A sharp lower bound independent of the Euclidean tail. -/
theorem radial_lower (hl : 0 < lam) (y : ℂ × E) :
    ‖y.1‖ ^ lam - 1 ≤ lam * pathDist lam 0 y := by
  rw [mul_comm, ← div_le_iff₀ hl]
  apply le_pathDist
  intro l h
  rw [div_le_iff₀ hl,mul_comm l]
  have hb := (le_abs_self _).trans (h.radial_bound hl)
  have hr : ‖y.1‖ ^ lam ≤ radial lam y.1 := by
    rw [radial,Real.rpow_div_two_eq_sqrt _ (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (Real.le_sqrt_of_sq_le (by linarith)) hl.le
  have hz : radial lam (0 : ℂ × E).1 = 1 := by simp [radial]
  rw [hz] at hb
  linarith

/-- In fact the distance multiplied by lam differs from the power of the
radius by at most one on the whole first complex line. -/
theorem radial_estimate (hl : 0 < lam) (hu : lam < 1) (z : ℂ) :
    ‖z‖ ^ lam - 1 ≤ lam * pathDist lam (0:ℂ × E) (z,0) ∧
      lam * pathDist lam (0:ℂ × E) (z,0) ≤ ‖z‖ ^ lam := by
  refine ⟨radial_lower hl (z,(0:E)), ?_⟩
  have h := (pathDist_le_single lam z (0:E)).trans (distance_le hl hu z (0:E))
  simp only [norm_zero,add_zero] at h
  refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
  field_simp

/-- The asymptotic stated just before Proposition 5.1. -/
theorem radial_asymptotic (hl : 0 < lam) (hu : lam < 1)
    {ι : Type*} {L : Filter ι} {z : ι → ℂ} (hz : Tendsto (fun i => ‖z i‖) L atTop) :
    Tendsto (fun i => pathDist lam (0:ℂ × E) (z i,0) / (‖z i‖ ^ lam)) L (𝓝 (1/lam)) := by
  have ht : Tendsto (fun i => ‖z i‖ ^ lam) L atTop := (tendsto_rpow_atTop hl).comp hz
  have h₁ : Tendsto (fun i => 1 / lam - (1 / lam) / ‖z i‖ ^ lam) L (𝓝 (1 / lam)) := by
    simpa using tendsto_const_nhds (x := 1 / lam) |>.sub (ht.const_div_atTop (1 / lam))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have hh := (radial_estimate (E := E) hl hu (z i)).1
    field_simp
    linarith
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have hh := (radial_estimate (E := E) hl hu (z i)).2
    field_simp
    linarith

end KahlerRigidity.ExampleMetric
