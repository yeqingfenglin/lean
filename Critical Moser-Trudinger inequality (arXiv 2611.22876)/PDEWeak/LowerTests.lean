import PDEWeak.BedfordTaylor
import PDEWeak.TaylorLower

/-! # Determinant bound at a lower contact on an arbitrary open set -/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA
open scoped ContDiff ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ}
    {x : ComplexModel n}

/-- At a lower contact with positive definite complex Hessian, strict excess
over the upper semicontinuous density would persist on a smaller ball.
A downward quadratic perturbation then allows comparison with an upward
shift of the Taylor polynomial. -/
theorem BTSolution.lower_det (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : UpperSemicontinuousAt f x)
    {ψ : ComplexModel n → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : (complexHessian ψ x).PosDef) (he : ψ x = u x)
    (hle : ∀ᶠ z in 𝓝 x, ψ z ≤ u z) : (complexHessian ψ x).det.re ≤ f x := by
  by_contra! hstrict
  obtain ⟨q,hq,hqx,hH,ht⟩ := taylor_lower hψ
  have hq2 : ContDiff ℝ 2 q := hq.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [← hH] at hpos hstrict
  obtain ⟨b,hb,hnear⟩ := strict_nearby hq2.contDiffAt hpos hf hstrict
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hnear.and (ht (b/2) (half_pos hb))).and (hle.and (Ω.isOpen.eventually_mem hx)))
  have hpos' : 0 < b*s^2 := by positivity
  let c := -(b*s^2/2)
  have hsm : ContDiff ℝ ∞ (tilt q x b c) := by
    have ht' : ContDiff ℝ ∞ (fun y : ComplexModel n => ‖y-x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    unfold tilt
    simp_rw [dist_eq_norm]
    exact (hq.sub (contDiff_const.mul ht')).sub contDiff_const
  have htest (y : ComplexModel n) (hy : y ∈ ball x s) :
      (complexHessian (tilt q x b c) y).PosSemidef ∧
      f y ≤ (complexHessian (tilt q x b c) y).det.re := by
    obtain ⟨hd,hpd,hlt⟩ := (hsub (ball_subset_closedBall hy)).1.1
    rw [(tilt_hessian hd x b c).2]
    exact ⟨hpd.posSemidef,hlt.le⟩
  have hcomp := h.compare_ball hn hu (fun _ hy => (hsub hy).2.2) hsm
    (fun y hy => (htest y hy).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (htest y hy).2)
    (by
      intro y hy
      have hl := (hsub (sphere_subset_closedBall hy)).1.2
      have hu' := (hsub (sphere_subset_closedBall hy)).2.1
      unfold tilt c
      rw [mem_sphere.mp hy] at hl ⊢
      linarith)
    x (mem_ball_self hs)
  simp only [tilt,dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,hqx,he,c] at hcomp
  linarith

end PDEWeak
