import PDEWeak.RoughModelRadial
import PDEWeak.RoughModelScalarBase
import PDEWeak.RoughModelOscillation

/-!
# Failure of every positive Hölder exponent for the Hessian

Along the first real coordinate ray, the second derivative in the
corresponding imaginary direction sees the slowly decaying logarithmic
factor. A Hölder estimate would determine its value at the origin by
continuity, so the argument requires no regularity assumption there.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Filter Metric Set InnerProductSpace
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open PshLines (realHessian realHessian_add realHessian_eq_fderiv realHessian_norm_sq)
open PshLines.FirstPass.MongeAmpere (coordinateVector)
noncomputable section
namespace PDEWeak.RoughModel

variable {β r t : ℝ}

private def ray (t : ℝ) : Space := t • coordinateVector 0

private def transverse : Space := Complex.I • coordinateVector 0

private theorem ray_dist (ht : 0 < t) : dist (ray t) 0 = t := by
  simp [ray,coordinateVector,norm_smul,Real.norm_of_nonneg ht.le]

private theorem transverse_unit : ‖transverse‖ = 1 := by
  simp [transverse,norm_smul,coordinateVector]

private theorem transverse_hessian (ht : 0 < t) (ht' : t < 1) :
    fderiv ℝ (fderiv ℝ solution) (ray t) transverse transverse =
      2 + 2 * (q (t^2) + q (t^2)^2) := by
  have hr : radial (ray t) = t^2 := by
    simp [radial,ray,coordinateVector,Real.norm_of_nonneg ht.le]
  have hp : 0 < t^2 := sq_pos_of_pos ht
  have hu : t^2 ≤ 5 := by nlinarith
  have hf : ContDiffAt ℝ 2 profile (radial (ray t)) := by
    rw [hr]
    exact (profile_smooth hp hu).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hd : ContDiffAt ℝ 2 (fun y : Space => profile (radial y)) (ray t) :=
    hf.comp _ (contDiff_infty.mp radial_smooth 2).contDiffAt
  have h₂ := radial_second (F := profile) (ε := 0) (z := ray t)
    (by simpa only [add_zero] using hf) transverse transverse
  simp only [add_zero,hr,profile_deriv hp hu] at h₂
  have hnorm : ‖transverse 0‖ = 1 := by simp [transverse,coordinateVector]
  have horth : ⟪ray t 0,transverse 0⟫ = 0 := by
    simp [ray,transverse,coordinateVector]
  rw [← realHessian_eq_fderiv]
  change realHessian ((fun z : Space => ‖z‖^2) + (fun y => profile (radial y)))
    (ray t) transverse transverse = _
  rw [realHessian_add (contDiff_norm_sq ℝ).contDiffAt hd,realHessian_norm_sq,
    realHessian_eq_fderiv,h₂,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    transverse_unit,hnorm,horth]
  ring

/-- Even comparison with the Hessian at the single point zero rules out
a Hölder bound on an arbitrarily small ball. -/
theorem solution_hessian_oscillation (hβ : 0 < β) (hr : 0 < r) (C : ℝ) :
    ∃ z ∈ ball (0 : Space) r, C * dist z 0 ^ β <
      ‖fderiv ℝ (fderiv ℝ solution) z - fderiv ℝ (fderiv ℝ solution) 0‖ := by
  by_contra! h
  let H := fderiv ℝ (fderiv ℝ solution)
  let A := H 0 transverse transverse
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, |2 + 2 * (q (t^2) + q (t^2)^2) - A| ≤ C * t^β := by
    filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    have hz := h (ray t) (mem_ball.mpr ((ray_dist ht.1).trans_lt ht.2))
    rw [ray_dist ht.1] at hz
    let D := H (ray t) - H 0
    have hb := ((D transverse).le_opNorm transverse).trans
      (mul_le_mul_of_nonneg_right (D.le_opNorm transverse) (norm_nonneg _))
    rw [transverse_unit,mul_one,mul_one] at hb
    rw [← transverse_hessian ht.1 ht'.2,← Real.norm_eq_abs]
    exact hb.trans hz
  have hq : ContinuousAt (fun t : ℝ => q (t^2)) 0 :=
    (q_cont (by norm_num) (by norm_num)).comp (continuousAt_id.pow 2)
  have hleft : ContinuousAt (fun t : ℝ => |2 + 2 * (q (t^2) + q (t^2)^2) - A|) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul (hq.add (hq.pow 2)))).sub
      continuousAt_const).abs
  have hright : ContinuousAt (fun t : ℝ => C * t^β) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le))
  have h0 := le_of_tendsto_of_tendsto
    (hleft.tendsto.mono_left nhdsWithin_le_nhds)
    (hright.tendsto.mono_left nhdsWithin_le_nhds) he
  have hA : A = 2 := by
    simp [Real.zero_rpow hβ.ne'] at h0
    linarith
  obtain ⟨t,hsmall,hdecay,ht⟩ := (he.and ((slow_decay hβ C).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)))).exists
  rw [hA] at hsmall
  have hp := q_pos (sq_pos_of_pos ht.1) (by nlinarith [ht.1,ht.2])
  linarith only [(le_abs_self _).trans hsmall,hdecay,hp,sq_nonneg (q (t^2))]

theorem solution_hessian_not_holder (hβ : 0 < β) (hr : 0 < r) :
    ¬ ∃ C : ℝ, ∀ x ∈ ball (0 : Space) r, ∀ y ∈ ball (0 : Space) r,
      ‖fderiv ℝ (fderiv ℝ solution) y - fderiv ℝ (fderiv ℝ solution) x‖ ≤
        C * dist y x ^ β := by
  rintro ⟨C,hC⟩
  obtain ⟨z,hz,h⟩ := solution_hessian_oscillation hβ hr C
  exact h.not_ge (hC 0 (mem_ball_self hr) z hz)

theorem solution_hessian_seminorm_top (hβ : 0 < β) (hr : 0 < r) :
    holderSeminormOn (fderiv ℝ (fderiv ℝ solution)) (ball (0 : Space) r) β = ⊤ := by
  by_contra h
  exact solution_hessian_not_holder hβ hr
    ⟨_,(holderSeminormOn_le_iff hβ.le ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal h).ge⟩

theorem solution_c2HolderNorm_top (hβ : 0 < β) (hr : 0 < r) :
    c2HolderNorm solution (ball (0 : Space) r) β = ⊤ := by
  rw [c2HolderNorm,solution_hessian_seminorm_top hβ hr,add_top]

end PDEWeak.RoughModel
