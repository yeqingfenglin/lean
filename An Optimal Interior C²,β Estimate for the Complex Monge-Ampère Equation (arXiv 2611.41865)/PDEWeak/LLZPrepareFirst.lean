import PDEWeak.LLZPrepareGreen
import PDEWeak.FrozenBoundary

/-!
# First Green average for the normalized reference potential

Extend only the C¹ potential on a slightly smaller ball. Its Green
average is globally C². The determinant bound still follows from the
original local Bedford–Taylor equation on all averaging balls.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set Filter InteriorCMA InteriorCMA.Regularity
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.LLZPrepare

variable {n : ℕ} {u f w : ComplexModel n → ℝ} {x : ComplexModel n}
    {α K β L V r t d : ℝ}
local notation "X" => ComplexModel n

private theorem inside (ht : t ≤ 1/4) (hx : x ∈ closedBall (0:X) (9/8)) :
    closedBall x t ⊆ ball (0:X) (7/4) := by
  intro z hz
  apply mem_ball.mpr
  linarith [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_triangle z x 0]

private theorem change_average (ht : 0 < t) (ht1 : t ≤ 1/4)
    (he : EqOn u w (closedBall 0 (7/4))) (hx : x ∈ closedBall (0:X) (9/8)) :
    green u t =ᶠ[𝓝 x] green w t := by
  have hx' : x ∈ ball (0:X) (3/2) := closedBall_subset_ball (by norm_num) hx
  filter_upwards [isOpen_ball.eventually_mem hx'] with y hy
  apply green_eq ht
  intro z hz
  apply he
  apply mem_closedBall.mpr
  linarith [mem_ball.mp hy, mem_closedBall.mp hz, dist_triangle z y 0]

private theorem first_hessian (hw : Continuous w)
    (hgw : GradientBound w (ball (0:X) (7/4)) α K) (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (hr : 0 < r) (hr1 : r ≤ 1/4) (hx : x ∈ closedBall (0:X) (9/8)) :
    ‖fderiv ℝ (fderiv ℝ (green w (r^2))) x‖ ≤
      10 * (2*(n:ℝ)+1) * K * (r^2:ℝ) ^ (α-1) := by
  let p := (1/8:ℝ) • x
  have hp : dist p 0 ≤ 1/4 := by
    unfold p
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.mp hx]
  have hxp : x ∈ ball p 1 := by
    have he : x - p = (1-1/8:ℝ) • x := by rw [sub_smul,one_smul]
    rw [mem_ball,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.mp hx]
  have hi : ball p (3/2) ⊆ ball 0 (7/4) := by
    intro z hz
    exact mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z p 0])
  have hg : GradientBound w (ball p (3/2)) α K :=
    ⟨fun _ hz => hgw.diff _ (hi hz),fun _ hz _ hy => hgw.holder _ (hi hz) _ (hi hy)⟩
  exact (frozen_boundary_hessian hw hg hα hα1 hK hxp hr hr1 x (mem_closedBall_self hr.le)).2

theorem first (hn : 0 < n) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK : 0 < K)
    (hr : 0 < r) (hr1 : r ≤ 1/4)
    (hs : BTSolution (interiorBall 0) u f) (hg : GradientBound u (ball 0 2) α K)
    (hv : ∀ z ∈ ball 0 2, ‖fderiv ℝ u z‖ ≤ V)
    (hh : ∀ z ∈ ball 0 2, ∀ y ∈ ball 0 2, |f z - f y| ≤ L * dist y z ^ β)
    (hd : 0 ≤ d) (hdf : ∀ z ∈ ball 0 2, d ≤ root f z) :
    ∃ w : X → ℝ, ContDiff ℝ 2 w ∧ ∀ x ∈ closedBall (0:X) (9/8),
      (complexHessian w x).PosSemidef ∧ d^n ≤ (complexHessian w x).det.re ∧
      |w x - u x| ≤ K * (r^2:ℝ) ^ (1+α) ∧ ‖fderiv ℝ w x‖ ≤ V ∧
      ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ 10 * (2*(n:ℝ)+1) * K * (r^2:ℝ) ^ (α-1) := by
  have ht := sq_pos_of_pos hr
  have ht1 : r^2 ≤ 1/4 := by nlinarith
  obtain ⟨v,g,hv',hg',heu,hef,hsol⟩ := interior_extensions hs hα hβ hK hg hh
  obtain ⟨a,ha,hea⟩ := local_extension (hg.one hα)
  have hi : ball (0:X) (7/4) ⊆ ball (0:X) 2 := ball_subset_ball (by norm_num)
  have hga : GradientBound a (ball (0:X) (7/4)) α K :=
    gradient_congr isOpen_ball (hea.mono ball_subset_closedBall)
      ⟨fun _ hz => hg.diff _ (hi hz),fun _ hz _ hy => hg.holder _ (hi hz) _ (hi hy)⟩
  have he : EqOn v a (closedBall 0 (7/4)) :=
    (heu.symm.mono (closedBall_subset_ball (by norm_num))).trans hea
  have hmix := hsol.mixed_continuous hn hv' ((gradient_congr isOpen_ball heu hg).one hα) hg'
  have hroot : Continuous (root g) := hg'.rpow_const (fun _ => Or.inr (by positivity))
  have hc := green_two ha ht
  refine ⟨_,hc,?_⟩
  intro x hx
  have hsub := inside ht1 hx
  have hx' := hsub (mem_closedBall_self ht.le)
  have hchg := change_average ht ht1 he hx
  have hfloor : d ≤ green (root g) (r^2) x := by
    apply lower hroot ht
    intro z hz
    change d ≤ g z ^ (n:ℝ)⁻¹
    rw [← hef (hi (hsub hz))]
    exact hdf z (hi (hsub hz))
  have hdet : (complexHessian (green a (r^2)) x).PosSemidef ∧
      d^n ≤ (complexHessian (green a (r^2)) x).det.re := by
    apply (mixed_iff_det hn (complexHessian_isHermitian hc.contDiffAt) hd).mp
    intro M hM hdet
    rw [← complexPart_eq,← hchg.fderiv.fderiv_eq,complexPart_eq]
    exact (mul_le_mul_of_nonneg_left hfloor (by positivity : 0 ≤ (n:ℝ))).trans
      (hmix _ ht _ (hsub.trans hi) M hM hdet)
  refine ⟨hdet.1,hdet.2,?_,?_,first_hessian ha.continuous hga hα hα1 hK hr hr1 hx⟩
  · have hle : u x ≤ green a (r^2) x := by
      rw [heu (hi hx'),← hchg.eq_of_nhds]
      apply green_lower ht (radial_integrable hv' _ _)
      intro s hs'
      apply psh_submean_every_ball (o := 0) hsol.equation.1.1 _ _ hs'.1
      exact (closedBall_subset_closedBall hs'.2.le).trans (hsub.trans hi)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), hea (ball_subset_closedBall hx')]
    exact green_taylor_upper ha.continuous ht hK.le hα.le
      (fun _ hz => hga.diff _ (hsub hz)) (fun _ hz => hga.holder _ hx' _ (hsub hz))
  rw [green_gradient ha ht]
  apply G_norm (ha.continuous_fderiv one_ne_zero) ht
  intro z hz
  have hza : u =ᶠ[𝓝 z] a :=
    (hea.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hz))
  rw [← hza.fderiv_eq]
  exact hv z (hi (hsub hz))

end PDEWeak.LLZPrepare
