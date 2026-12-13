import KEBall.RayODE
import KEBall.Pohozaev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The equation satisfied by the squared-radius profile on the disc

Only the values of the potential on the closed disc enter radial symmetry.
The derivative calculations take place on the punctured open disc.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace PaperAudit

variable {u : E 1 → ℝ} {v : ℝ → ℝ} {μ : ℝ}

/-- Local form of the KE-ball radial complex Hessian computation.
It does not require the profile to have derivatives at zero. -/
private theorem disc_hessian_profile {x : E 1}
    (hs : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ v t) :
    (complexHessian (fun y : E 1 => v (‖y‖ ^ 2)) x).det =
      ((deriv v (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv (deriv v) (‖x‖ ^ 2) : ℝ) : ℂ) := by
  have hnear : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_norm.pow 2).continuousAt (isOpen_Ioo.mem_nhds hs)
  have hbar : partialBar 0 (fun y : E 1 => (v (‖y‖ ^ 2) : ℂ)) =ᶠ[𝓝 x]
      fun y => ((deriv v (‖y‖ ^ 2) : ℝ) : ℂ) * complexCoord y 0 := by
    filter_upwards [hnear] with y hy
    exact partialBar_ofReal_comp_norm_sq
      ((hv _ hy).differentiableAt (by simp)).hasDerivAt 0
  have hd : ContDiffAt ℝ ∞ (deriv v) (‖x‖ ^ 2) :=
    (hv _ hs).derivWithin (by simp)
  have hdd := (hd.differentiableAt (by simp)).hasDerivAt
  have hdcomp := hdd.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcoeff : DifferentiableAt ℝ (fun y : E 1 => ((deriv v (‖y‖ ^ 2) : ℝ) : ℂ)) x := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x hdcomp).differentiableAt
    exact h
  rw [Matrix.det_fin_one]
  change dz (realDirection 0) (imagDirection 0)
    (partialBar 0 (fun y : E 1 => (v (‖y‖ ^ 2) : ℂ))) x = _
  rw [LogDetAux.dz_congr_of_eventuallyEq hbar,
    dz_mul_differentiableAt hcoeff ((smooth_complexCoord 0).differentiable (by simp) x)]
  change partialZ 0 (fun y : E 1 => ((deriv v (‖y‖ ^ 2) : ℝ) : ℂ)) x * complexCoord x 0 +
    ((deriv v (‖x‖ ^ 2) : ℝ) : ℂ) * partialZ 0 (fun y => complexCoord y 0) x = _
  have hcoord : star (complexCoord x 0) * complexCoord x 0 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Fin.sum_univ_one] using sum_star_complexCoord_mul x
  rw [partialZ_ofReal_comp_norm_sq hdd, partialZ_complexCoord, mul_assoc, hcoord]
  simp only [if_true, mul_one, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The radial derivative produces the same flux on each concentric circle. -/
theorem disc_profile_slope {x : E 1}
    (hs : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ v t)
    (he : ∀ y ∈ closedUnitBall 1, u y = v (‖y‖ ^ 2)) :
    boundarySlope u x = ‖x‖ ^ 2 * deriv v (‖x‖ ^ 2) := by
  have hx : x ∈ unitBall 1 := by
    rw [unitBall, mem_ball, dist_zero_right]
    nlinarith [hs.2]
  have heq : u =ᶠ[𝓝 x] fun y => v (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact he y (ball_subset_closedBall hy)
  have d := ((hv _ hs).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def] at d
  rw [boundarySlope, heq.fderiv_eq, d.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- The flux equation on the punctured disc is regular in squared radius. -/
theorem disc_profile_flux_deriv (hu : IsSolution 1 μ u)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ v t)
    (he : ∀ y ∈ closedUnitBall 1, u y = v (‖y‖ ^ 2))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : E 1} (hx : ‖x‖ ^ 2 = t) :
    HasDerivAt (fun s => s * deriv v s) (μ * Real.exp (-v t)) t := by
  have hxb : x ∈ unitBall 1 := by
    rw [unitBall, mem_ball, dist_zero_right]
    nlinarith [ht.2]
  have heq : u =ᶠ[𝓝 x] fun y => v (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
    exact he y (ball_subset_closedBall hy)
  have hdet := hu.2.2.2.1 x hxb
  have hs : ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 := hx.symm ▸ ht
  rw [complexHessian_congr_of_eventuallyEq heq, disc_hessian_profile hs hv,
    he x (ball_subset_closedBall hxb), hx, ← Complex.ofReal_mul] at hdet
  have hd : ContDiffAt ℝ ∞ (deriv v) t := (hv _ ht).derivWithin (by simp)
  have d := (hasDerivAt_id' t).mul (hd.differentiableAt (by simp)).hasDerivAt
  exact d.congr_deriv (by rw [one_mul]; exact Complex.ofReal_injective hdet)

end PaperAudit
