import RayAverage
import PolarBase
import HalfLine

/-! # The disc inequality for tests with small angular oscillation

Choose a ray on which the Dirichlet cost does not exceed its average.
The oscillation bound compares the entire exponential integral with
the integral on that same ray.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open KEBall Filter MeasureTheory Metric Set

namespace PaperAudit

variable {L B δ : ℝ} {w : E 1 → ℝ}

theorem exists_ray_energy_le (hw : GoodTest L B w) :
    ∃ θ : Sphere 1, (∫ r in (0:ℝ)..1, 2*r*‖fderiv ℝ w (r • θ.val)‖^2) ≤ B / Real.pi := by
  have hC : Continuous (fun x => ‖fderiv ℝ w x‖^2) :=
    (hw.smooth.continuous_fderiv one_ne_zero).norm.pow 2
  have hc : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 1) 1)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hx (hw.outside x h.le))
  have hF : HasCompactSupport (fun x => ‖fderiv ℝ w x‖^2) :=
    (hc.fderiv ℝ).comp_left (g := fun A : E 1 →L[ℝ] ℝ => ‖A‖ ^ 2) (by simp)
  have hi := hC.integrable_of_hasCompactSupport (μ := volume) hF
  obtain ⟨hfi, he⟩ := ray_average hC
  obtain ⟨θ,hθ⟩ := exists_le_integral hfi
  refine ⟨θ,hθ.trans (he.symm.le.trans ?_)⟩
  have h : (∫ x in unitBall 1, ‖fderiv ℝ w x‖^2) ≤ B :=
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans hw.energy
  rw [setIntegral_volume0]
  norm_num [one_div]
  rw [div_eq_inv_mul B]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem ray_compare (hw : GoodTest L B w)
    (hosc : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → w x ≤ w y + δ)
    (θ : Sphere 1) :
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) ≤
      (∫ r in (0:ℝ)..1, 2*r*Real.exp (w (r • θ.val))) * Real.exp δ := by
  have hc : Continuous (fun x => Real.exp (w x)) := hw.smooth.continuous.rexp
  obtain ⟨hfi, he⟩ := ray_average hc
  obtain ⟨φ,hφ⟩ := exists_integral_le hfi
  refine he.le.trans (hφ.trans ?_)
  rw [← intervalIntegral.integral_mul_const]
  have hcont (z : Sphere 1) : Continuous (fun r : ℝ => 2*r*Real.exp (w (r • z.val))) :=
    (continuous_const.mul continuous_id').mul (hc.comp (continuous_id'.smul continuous_const))
  apply intervalIntegral.integral_mono_on zero_le_one ((hcont φ).intervalIntegrable _ _)
    (((hcont θ).mul continuous_const).intervalIntegrable _ _)
  intro r hr
  have hn (z : Sphere 1) : ‖r • z.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, mem_sphere_zero_iff_norm.mp z.property, mul_one]
  have hm (z : Sphere 1) : r • z.val ∈ closedUnitBall 1 := by
    rw [closedUnitBall,mem_closedBall,dist_zero_right,hn]
    exact hr.2
  have h := Real.exp_le_exp.mpr (hosc _ (hm φ) _ (hm θ) ((hn φ).trans (hn θ).symm))
  rw [Real.exp_add] at h
  change _ ≤ 2*r*Real.exp (w (r • θ.val)) * Real.exp δ
  rw [mul_assoc (2*r)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hr.1)

theorem near_radial (hw : GoodTest L B w) (_hδ : 0 < δ)
    (hosc : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → w x ≤ w y + δ) :
    (∫ x in unitBall 1, Real.exp (w x) ∂volume0 1) ≤
      Real.exp (1 + B / (16 * Real.pi) + δ) := by
  obtain ⟨θ,hθ⟩ := exists_ray_energy_le hw
  have hz : w θ.val = 0 := hw.outside _ (mem_sphere_zero_iff_norm.mp θ.property).symm.le
  have h := ray_log hw.smooth θ.property hz
  refine (ray_compare hw hosc θ).trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine h.trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
  refine (div_le_div_of_nonneg_right hθ (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
  field_simp

end PaperAudit

#print axioms PaperAudit.near_radial
