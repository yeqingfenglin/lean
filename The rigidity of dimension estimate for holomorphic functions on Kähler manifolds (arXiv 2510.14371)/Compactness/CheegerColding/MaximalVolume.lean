import CheegerColding.VolumeCone

/-!
# Propagation of maximal volume

Relative volume comparison at the second center, applied at a
radius tending to infinity, removes the fixed offset between centers.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {n : ℕ} {o : Y} {c : ℝ}

theorem RelativeVolumeComparison.maximal_at_all
    (h : RelativeVolumeComparison μ (fun r => r^n))
    (hu : ∀ y : Y, ∀ r : ℝ, 0 < r → μ.real (ball y r) ≤ c*r^n)
    (hv : ∀ R : ℝ, 0 < R → μ.real (ball o R) = c*R^n)
    (y : Y) (r : ℝ) (hr : 0 < r) : μ.real (ball y r) = c*r^n := by
  refine (hu y r hr).antisymm ?_
  let d := dist o y
  have ht : Tendsto (fun R : ℝ => c*(1-d/R)^n*r^n) atTop (𝓝 (c*r^n)) := by
    simpa using (((((tendsto_const_nhds (x := d)).div_atTop
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).const_sub 1).pow n).const_mul c).mul_const (r^n)
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop d, eventually_ge_atTop r] with R hR hrR
  have hRs : 0 < R := hr.trans_le hrR
  have hs : ball o (R-d) ⊆ ball y R := by
    intro x hx
    exact mem_ball.mpr ((dist_triangle x o y).trans_lt
      ((lt_sub_iff_add_lt).mp (mem_ball.mp hx)))
  have hl := (measureReal_mono (μ := μ) hs measure_ball_lt_top.ne)
  rw [hv _ (sub_pos.mpr hR)] at hl
  apply le_of_mul_le_mul_right _ (pow_pos hRs n)
  calc
    c * (1-d/R)^n * r^n * R^n = c*(R-d)^n*r^n := by
      rw [mul_right_comm _ (r^n),mul_assoc c,← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hRs.ne']
    _ ≤ μ.real (ball y R)*r^n := mul_le_mul_of_nonneg_right hl (pow_nonneg hr.le _)
    _ ≤ μ.real (ball y r)*R^n := h y hr hrR

end CheegerColding