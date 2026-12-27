import PDEWeak.SmoothTestDef
import PDEWeak.TaylorLower

/-! # Passing from globally smooth to locally C² comparison tests -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open Metric Filter Set InteriorCMA
open scoped ContDiff Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak

variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ}

/-- At an interior maximum of the excess of a C² test over the potential,
replace it by its quadratic Taylor polynomial. One half of the quadratic
penalty absorbs the remainder. The other half gives room for a strict
upward shift of the test at the contact point. -/
theorem SmoothComparison.strict (h : SmoothComparison o u f)
    (hu : ContinuousOn u (ball o 1))
    (hf : ∀ x ∈ ball o 1, UpperSemicontinuousAt f x) :
    InteriorCMA.StrictComparison o u f := by
  intro x r hr hsub ψ hψ hb
  by_contra! hfail
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hc : ContinuousOn (fun z => ψ z - u z) (closedBall x r) := by
    intro z hz
    exact (hψ z hz).1.continuousAt.continuousWithinAt.sub (hu.mono hsub z hz)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,hx⟩ hc
  have hp : 0 < ψ z - u z := (sub_pos.mpr hfail).trans_le (hm hx)
  have hi : z ∈ ball x r := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hz)
    exact fun heq => hp.not_ge (sub_nonpos.mpr (hb z (mem_sphere.mpr heq)))
  obtain ⟨hs,hpd,hstrict⟩ := hψ z hz
  obtain ⟨q,hq,hqz,hH,ht⟩ := taylor_lower hs
  have hq2 : ContDiff ℝ 2 q := hq.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [← hH] at hpd hstrict
  obtain ⟨b,hb0,hnear⟩ := strict_nearby hq2.contDiffAt hpd (hf z (hsub hz)) hstrict
  obtain ⟨s,hs0,hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hnear.and (ht (b/2) (half_pos hb0))).and (isOpen_ball.eventually_mem hi))
  have hpos : 0 < b*s^2 := by positivity
  let c := ψ z - u z - b*s^2/4
  have hsm : ContDiff ℝ ∞ (tilt q z b c) := by
    have ht' : ContDiff ℝ ∞ (fun y : ComplexModel n => ‖y-z‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    unfold tilt
    simp_rw [dist_eq_norm]
    exact (hq.sub (contDiff_const.mul ht')).sub contDiff_const
  have he := h z s hs0 (fun _ hy => hsub (ball_subset_closedBall (hs' hy).2))
    (tilt q z b c) hsm
    (by
      intro y hy
      obtain ⟨hd,hP,hD⟩ := (hs' hy).1.1
      rw [(tilt_hessian hd z b c).2]
      exact ⟨hP,hD⟩)
    (by
      intro y hy
      have hlow := (hs' (sphere_subset_closedBall hy)).1.2
      have hmax : ψ y - u y ≤ ψ z - u z :=
        hm (ball_subset_closedBall (hs' (sphere_subset_closedBall hy)).2)
      unfold tilt c
      rw [mem_sphere.mp hy] at hlow ⊢
      linarith)
  simp only [tilt,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,hqz,c] at he
  linarith

end PDEWeak
