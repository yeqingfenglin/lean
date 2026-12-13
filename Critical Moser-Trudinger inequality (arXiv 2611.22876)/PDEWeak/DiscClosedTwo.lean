import KEBall.DirichletClosedBallC2Extension
import KEBall.BrezisMerleDiscMass

/-!
# Boundary regularity from one angular derivative on the disc

For a symmetric real Hessian H in dimension two, H(v,x) + H(Jv,Jx)
is the trace times the inner product of v and x. Differentiating the
angular derivative gives H(v,Jx). These two identities recover every
entry continuously away from the origin.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Filter Metric Set KEBall
open scoped ContDiff Laplacian Topology

noncomputable section

namespace PDEWeak

private def discCovector (x : E 1) : E 1 →L[ℝ] ℝ :=
  x (realIndex 0) • EuclideanSpace.proj (realIndex 0) +
    x (imagIndex 0) • EuclideanSpace.proj (imagIndex 0)

private theorem discCovector_apply (x v : E 1) :
    discCovector x v =
      x (realIndex 0) * v (realIndex 0) + x (imagIndex 0) * v (imagIndex 0) := by
  simp [discCovector]

private def discRecover (x : E 1) (F : ℝ) (R : E 1 →L[ℝ] ℝ) :
    E 1 →L[ℝ] E 1 →L[ℝ] ℝ :=
  (‖x‖ ^ 2)⁻¹ • ((F • discCovector x - R.comp (JCLM 1)).smulRight (discCovector x) +
    R.smulRight (discCovector (J x)))

private theorem discRecover_apply (x : E 1) (F : ℝ) (R : E 1 →L[ℝ] ℝ) (v w : E 1) :
    discRecover x F R v w =
      (‖x‖ ^ 2)⁻¹ * ((F * discCovector x v - R (J v)) * discCovector x w +
        R v * discCovector (J x) w) := by
  simp [discRecover, mul_add]

private theorem discRecover_eq {x : E 1} (hx : x ≠ 0) {F : ℝ} {R : E 1 →L[ℝ] ℝ}
    {H : E 1 →L[ℝ] E 1 →L[ℝ] ℝ}
    (hF : H (realDirection 0) (realDirection 0) +
      H (imagDirection 0) (imagDirection 0) = F)
    (hR : ∀ v, R v = H v (J x)) (hs : ∀ v w, H v w = H w v) :
    discRecover x F R = H := by
  have htrace (v : E 1) : F * discCovector x v - R (J v) = H v x := by
    rw [← hF, discCovector_apply, hR, realBilinear_interleaved H (J v) (J x),
      realBilinear_interleaved H v x]
    simp only [Fin.sum_univ_one, J_realIndex, J_imagIndex,
      hs (imagDirection 0) (realDirection 0)]
    ring
  ext v w
  rw [discRecover_apply, htrace, hR, ← div_eq_inv_mul, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    realLinear_interleaved (H v) x, realLinear_interleaved (H v) (J x),
    realLinear_interleaved (H v) w, norm_sq_interleaved]
  simp only [Fin.sum_univ_one, discCovector_apply, J_realIndex, J_imagIndex]
  ring

private theorem discRecover_continuousWithinAt {s : Set (E 1)} {p : E 1} (hp : p ≠ 0)
    {f : E 1 → ℝ} {R : E 1 → E 1 →L[ℝ] ℝ}
    (hf : ContinuousWithinAt f s p) (hR : ContinuousWithinAt R s p) :
    ContinuousWithinAt (fun x => discRecover x (f x) (R x)) s p := by
  apply continuousWithinAt_clm_apply.mpr
  intro v
  apply continuousWithinAt_clm_apply.mpr
  intro w
  simp only [discRecover_apply]
  have hc (u : E 1) : ContinuousWithinAt (fun x => discCovector x u) s p := by
    simp only [discCovector_apply]
    fun_prop
  have hj : ContinuousWithinAt (fun x => discCovector (J x) w) s p := by
    simp only [discCovector_apply, J_realIndex, J_imagIndex]
    fun_prop
  have hn : ContinuousWithinAt (fun x : E 1 => (‖x‖ ^ 2)⁻¹) s p :=
    (continuousWithinAt_id.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  exact hn.mul ((((hf.mul (hc v)).sub (continuousWithinAt_clm_apply.mp hR (J v))).mul
    (hc w)).add ((continuousWithinAt_clm_apply.mp hR v).mul hj))

/-- The disc equation and closed-ball differentiability of the angular
derivative recover the entire second derivative up to the boundary. -/
theorem disc_closed_two {w f : E 1 → ℝ}
    (hw : ContDiffOn ℝ 1 w (closedUnitBall 1))
    (hi : ContDiffOn ℝ 2 w (unitBall 1))
    (hf : ContinuousOn f (closedUnitBall 1))
    (he : ∀ x ∈ unitBall 1, Δ w x = f x)
    (ha : ContDiffOn ℝ 1 (fun x => fderivWithin ℝ w (closedUnitBall 1) x (J x))
      (closedUnitBall 1)) :
    ContDiffOn ℝ 2 w (closedUnitBall 1) := by
  let S := closedUnitBall 1
  let G := fderivWithin ℝ w S
  let A := fun x => G x (JCLM 1 x)
  let R := fun x => fderivWithin ℝ A S x - (G x).comp (JCLM 1)
  have hu : UniqueDiffOn ℝ S := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : E 1) 1)
    rw [interior_closedBall _ (by norm_num)]
    exact nonempty_ball.mpr (by norm_num)
  have hG : ContinuousOn G S := hw.continuousOn_fderivWithin hu le_rfl
  have hA : ContDiffOn ℝ 1 A S := by simpa only [A, JCLM_apply] using ha
  have hR : ContinuousOn R S := by
    apply (hA.continuousOn_fderivWithin hu le_rfl).sub
    exact hG.clm_comp continuousOn_const
  have hD (x : E 1) (hx : x ∈ unitBall 1) : HasFDerivAt w (G x) x := by
    unfold G
    rw [fderivWithin_of_mem_nhds (show S ∈ 𝓝 x from closedBall_mem_nhds_of_mem hx)]
    exact ((hi.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDG (x : E 1) (hx : x ∈ unitBall 1) : HasFDerivAt G (realHessian w x) x := by
    have hh : ContDiffAt ℝ 1 (fderiv ℝ w) x :=
      (hi.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (by norm_num)
    apply (hh.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (hD y hy).fderiv.symm
  have hHC : ContinuousOn (realHessian w) (unitBall 1) :=
    (hi.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_ball le_rfl
  apply contDiffOn_two_dirichlet_closedBall_of_hessian_limits hw.continuousOn hG hD hHC hDG
  intro p hp
  have hpS : p ∈ S := sphere_subset_closedBall hp
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hp]; norm_num)
  refine ⟨discRecover p (f p) (R p), ?_⟩
  apply ((discRecover_continuousWithinAt hp' (hf p hpS) (hR p hpS)).mono
    ball_subset_closedBall).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin hp']
    with x hx hx'
  apply discRecover_eq hx'
  · rw [← BrezisMerle.laplacian_eq_realHessian_disc]
    exact he x hx
  · intro v
    have hh := (hDG x hx).clm_apply ((JCLM 1).hasFDerivAt (x := x))
    unfold R A
    rw [fderivWithin_of_mem_nhds (show S ∈ 𝓝 x from closedBall_mem_nhds_of_mem hx), hh.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, JCLM_apply]
    ring
  · intro v z
    exact ((hi.contDiffAt (isOpen_ball.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq v z

end PDEWeak

