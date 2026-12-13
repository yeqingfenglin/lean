import PDEWeak.DiscGradient
import KEBall.BrezisMerleDiscMass
import KEBall.DirichletRotationCofactorEquation
import KEBall.ScalarLaplacian

/-!
# Angular derivatives of disc Poisson limits

The two correction terms in the differentiated Hessian cancel in the
trace because the complex structure is skew-symmetric. Thus the angular
derivative solves the Poisson equation with the differentiated source and
zero trace on the circle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 900000

open Filter Metric Set KEBall KEBall.BrezisMerle
open scoped ContDiff Laplacian Topology

namespace PDEWeak

private theorem disc_angular_commute {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E 1) :
    Δ (fun y => fderiv ℝ u y (JCLM 1 y)) x = fderiv ℝ (Δ u) x (JCLM 1 x) := by
  have hd (v : E 1) : DifferentiableAt ℝ (fun y => realHessian u y v v) x :=
    (((realHessian_contDiffAt hu.contDiffAt).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have he : Δ u = fun y => realHessian u y (realDirection 0) (realDirection 0) +
      realHessian u y (imagDirection 0) (imagDirection 0) :=
    funext (laplacian_eq_realHessian_disc u)
  rw [laplacian_eq_realHessian_disc, he,
    fderiv_fun_add (hd (realDirection 0)) (hd (imagDirection 0)), _root_.add_apply,
    fderiv_realHessian_apply hu.contDiffAt, fderiv_realHessian_apply hu.contDiffAt,
    realHessian_linearFieldDerivative isOpen_univ hu.contDiffOn (mem_univ x) (JCLM 1),
    realHessian_linearFieldDerivative isOpen_univ hu.contDiffOn (mem_univ x) (JCLM 1)]
  simp only [JCLM_apply, J_realDirection, J_imagDirection, map_neg, _root_.neg_apply]
  ring

private theorem disc_angular_uniform {D : ℕ → E 1 → E 1 →L[ℝ] ℝ} {F : E 1 → E 1 →L[ℝ] ℝ}
    (hD : TendstoUniformlyOn D F atTop (closedUnitBall 1)) :
    TendstoUniformlyOn (fun j x => D j x (JCLM 1 x)) (fun x => F x (JCLM 1 x)) atTop
      (closedUnitBall 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hD ⊢
  intro ε hε
  filter_upwards [hD ε hε] with j hj x hx
  rw [dist_eq_norm, ← _root_.sub_apply]
  have h := hj x hx
  rw [dist_eq_norm] at h
  refine ((F x - D j x).le_opNorm (JCLM 1 x)).trans_lt ?_
  rw [JCLM_apply, norm_J]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans_lt h

/-- Convergence of the source derivatives yields closed-disc C¹ regularity
of the angular derivative. -/
theorem disc_angular {u : ℕ → E 1 → ℝ} {w : E 1 → ℝ} {F : E 1 → E 1 →L[ℝ] ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hz : ∀ j x, x ∈ unitSphere 1 → u j x = 0)
    (hw : ContDiffOn ℝ 1 w (closedUnitBall 1)) (hf : ContinuousOn F (closedUnitBall 1))
    (hU : TendstoUniformlyOn (fun j => fderiv ℝ (u j)) (fderivWithin ℝ w (closedUnitBall 1))
      atTop (closedUnitBall 1))
    (hF : TendstoUniformlyOn (fun j => fderiv ℝ (Δ (u j))) F atTop (closedUnitBall 1)) :
    ContDiffOn ℝ 1 (fun x => fderivWithin ℝ w (closedUnitBall 1) x (J x)) (closedUnitBall 1) := by
  let v (j : ℕ) (x : E 1) := fderiv ℝ (u j) x (JCLM 1 x)
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    ((hu j).fderiv_right (m := ∞) (by simp)).clm_apply (JCLM 1).contDiff
  have hv0 (j : ℕ) (x : E 1) (hx : x ∈ unitSphere 1) : v j x = 0 :=
    dirichlet_linearFieldDerivative_zero_on_sphere
      ⟨univ, isOpen_univ, subset_univ _, (hu j).contDiffOn⟩ (hz j) (JCLM 1)
      (fun y _ => by rw [JCLM_apply, inner_J_self_zero]) hx
  have hs : UniqueDiffOn ℝ (closedUnitBall 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E 1) 1)
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  have hDc := (hw.continuousOn_fderivWithin hs le_rfl).clm_apply (JCLM 1).continuous.continuousOn
  have hFc := hf.clm_apply (JCLM 1).continuous.continuousOn
  have hLap : TendstoUniformlyOn (fun j => Δ (v j)) (fun x => F x (JCLM 1 x)) atTop
      (closedUnitBall 1) :=
    (disc_angular_uniform hF).congr
      (Eventually.of_forall fun j x _ => (disc_angular_commute (hu j) x).symm)
  simpa only [JCLM_apply] using (disc_one hv hv0 hDc hFc (disc_angular_uniform hU) hLap).1

end PDEWeak
