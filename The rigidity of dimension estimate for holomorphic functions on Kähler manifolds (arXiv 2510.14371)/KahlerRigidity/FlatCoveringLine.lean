import KahlerRigidity.CheegerColding.HolomorphicImageCritical
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Instances.Matrix

/-!
# A holomorphic test for critical values along a complex line

Let `e` be a homeomorphism between domains of equal complex dimension,
holomorphic in the forward direction. Along a complex line in the target,
the cube of the complex Jacobian at the inverse point is holomorphic.
The adjugate formula for the inverse differential shows that the derivative
extends by zero at critical values. A first-zero estimate on line segments
justifies differentiability at these values without assuming any regularity
of the inverse beyond continuity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric
open scoped Topology

namespace KahlerRigidity.FlatCovering

/-- If a candidate for the derivative vanishes continuously on the zero set,
checking the derivative away from the zero set suffices. -/
private theorem derivative_at_zero {f D : ℂ → ℂ} {x : ℂ}
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (hD : ContinuousAt D x)
    (hx : f x = 0) (hDx : D x = 0)
    (hd : ∀ᶠ z in 𝓝 x, f z ≠ 0 → HasDerivAt f (D z) z) :
    HasDerivAt f 0 x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ z in 𝓝 x, ‖D z‖ < ε :=
    hD.norm.eventually (gt_mem_nhds (by simpa [hDx] using hε))
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp (hf.and (hd.and hb))
  filter_upwards [ball_mem_nhds x hr] with y hy
  simp only [hx, sub_zero, smul_zero]
  let l : ℝ → ℂ := fun t => y + t • (x-y)
  have hl (t : ℝ) : HasDerivAt l (x-y) t := by
    simpa only [l,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (x-y)).const_add y
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (l t) x < r := by
    have he : l t - x = (1-t) • (y-x) := by unfold l; module
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])) ?_
    rwa [← dist_eq_norm]
  let g := f ∘ l
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := fun t ht =>
    ((hu (hmem t ht)).1.comp (hl t).continuousAt).continuousWithinAt
  have hc : IsCompact (Icc (0:ℝ) 1 ∩ g ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b,hb⟩ := hc.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,by
    change f (l 1) = 0
    simpa [l] using hx⟩
  have hsub : Icc (0:ℝ) b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hb.1.1.2
  have hbound := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f' := fun t => D (l t) * (x-y)) (C := ε * ‖y-x‖) (hg.mono hsub) (by
      intro t ht
      have hmt := hsub (Ico_subset_Icc_self ht)
      have hne : f (l t) ≠ 0 := fun h => ht.2.not_ge (hb.2 ⟨hmt,h⟩)
      exact (((hu (hmem t hmt)).2.1 hne).comp t (hl t)).hasDerivWithinAt) (by
      intro t ht
      rw [norm_mul,norm_sub_rev x y]
      exact mul_le_mul_of_nonneg_right
        (hu (hmem t (hsub (Ico_subset_Icc_self ht)))).2.2.le (norm_nonneg _))
      b ⟨hb.1.1.1,le_rfl⟩
  have he : g b = 0 := hb.1.2
  have he' : g 0 = f y := by simp [g,l]
  rw [he,he',zero_sub,norm_neg,sub_zero] at hbound
  exact hbound.trans (mul_le_of_le_one_right (by positivity) hb.1.1.2)

end KahlerRigidity.FlatCovering

namespace KahlerRigidity.CheegerColding.HolomorphicImage

open KahlerRigidity.FlatCovering
open private jac jac_ne_zero_iff analytic_jac from KahlerRigidity.CheegerColding.HolomorphicImageCritical

variable {n : ℕ}
local notation "C" => (Fin n → ℂ)

/-- The vector obtained by applying the adjugate is polynomial in the
entries of the endomorphism. -/
private def adj (v : C) (A : C →L[ℂ] C) : C :=
  (LinearMap.toMatrix' A.toLinearMap).adjugate.mulVec v

private theorem continuous_adj (v : C) : Continuous (adj v) := by
  have hm : Continuous (fun A : C →L[ℂ] C => LinearMap.toMatrix' A.toLinearMap) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact (continuous_apply i).comp (continuous_id.clm_apply continuous_const)
  exact hm.matrix_adjugate.matrix_mulVec continuous_const

private theorem adj_inv (v : C) (L : C ≃L[ℂ] C) :
    adj v L.toContinuousLinearMap =
      LinearMap.det L.toContinuousLinearMap.toLinearMap • L.symm v := by
  let A := LinearMap.toMatrix' L.toContinuousLinearMap.toLinearMap
  have he : A.mulVec (L.symm v) = v := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    exact L.apply_symm_apply v
  change A.adjugate.mulVec v = _
  calc
    _ = A.adjugate.mulVec (A.mulVec (L.symm v)) := by rw [he]
    _ = A.det • L.symm v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = _ := by rw [← LinearMap.det_toMatrix']

variable {e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)}

/-- The inverse is regular wherever the forward determinant is nonzero. -/
private theorem inverse_regular (he : AnalyticOnNhd ℂ e e.source)
    {y : C} (hy : y ∈ e.target) (hn : jac e (e.symm y) ≠ 0) :
    ∃ L : C ≃L[ℂ] C, L.toContinuousLinearMap = fderiv ℂ e (e.symm y) ∧
      HasFDerivAt e.symm L.symm.toContinuousLinearMap y := by
  obtain ⟨L,hL⟩ := jac_ne_zero_iff.mp hn
  have hd : HasFDerivAt e L.toContinuousLinearMap (e.symm y) := by
    rw [hL]
    exact (he _ (e.map_target hy)).differentiableAt.hasFDerivAt
  exact ⟨L,hL,hd.of_local_left_inverse (e.symm.continuousAt hy) (e.eventually_right_inverse hy)⟩

/-- Restrict the cube of the inverse pullback of the Jacobian to a line. -/
theorem analytic_jac_line (he : AnalyticOnNhd ℂ e e.source) (y v : C) :
    let l := fun t : ℂ => y + t • v
    AnalyticOnNhd ℂ (fun t => (jac e (e.symm (l t)))^3) (l ⁻¹' e.target) := by
  intro l
  let u := e.symm ∘ l
  let f := fun t => (jac e (u t))^3
  let D := fun t => 3 * jac e (u t) *
    fderiv ℂ (jac e) (u t) (adj v (fderiv ℂ e (u t)))
  have hl (t : ℂ) : HasDerivAt l v t := by
    simpa only [l,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
  have ho := e.open_target.preimage (show Continuous l from continuous_iff_continuousAt.mpr
    fun t => (hl t).continuousAt)
  have hu (t) (ht : l t ∈ e.target) : ContinuousAt u t :=
    (e.symm.continuousAt ht).comp (hl t).continuousAt
  have hf (t) (ht : l t ∈ e.target) : ContinuousAt f t := by
    have ha : AnalyticAt ℂ e (u t) := he _ (e.map_target ht)
    exact ((analytic_jac ha).continuousAt.comp (hu t ht)).pow 3
  have hd (t) (ht : l t ∈ e.target) (hne : f t ≠ 0) : HasDerivAt f (D t) t := by
    have hj : jac e (u t) ≠ 0 := fun h => hne (by simp [f,h])
    obtain ⟨L,hL,hg⟩ := inverse_regular he ht hj
    have hder : HasDerivAt u (L.symm v) t := hg.comp_hasDerivAt t (hl t)
    have h := (analytic_jac (he _ (e.map_target ht))).differentiableAt.hasFDerivAt
    have heq : adj v (fderiv ℂ e (u t)) = jac e (u t) • L.symm v := by
      unfold jac
      rw [show fderiv ℂ e (u t) = L.toContinuousLinearMap from hL.symm]
      exact adj_inv v L
    have hpow := (h.comp_hasDerivAt t hder).pow 3
    change HasDerivAt f (_ * (jac e (u t)) ^ (3 - 1) *
      fderiv ℂ (jac e) (u t) (L.symm v)) t at hpow
    convert hpow using 1
    unfold D
    rw [heq, map_smul, smul_eq_mul]
    norm_num
    ring
  apply DifferentiableOn.analyticOnNhd _ ho
  intro t ht
  by_cases hne : f t = 0
  · have ha : AnalyticAt ℂ e (u t) := he _ (e.map_target ht)
    have hj := analytic_jac ha
    have hD : ContinuousAt D t := by
      have h := hu t ht
      exact (continuousAt_const.mul (hj.continuousAt.comp h)).mul
        ((hj.fderiv.continuousAt.comp h).clm_apply
          ((continuous_adj v).continuousAt.comp (ha.fderiv.continuousAt.comp h)))
    have hz : D t = 0 := by
      have hj0 : jac e (u t) = 0 := by simpa [f] using hne
      simp [D,hj0]
    exact (derivative_at_zero ((ho.eventually_mem ht).mono hf) hD hne hz
      ((ho.eventually_mem ht).mono hd)).differentiableAt.differentiableWithinAt
  · exact (hd t ht hne).differentiableAt.differentiableWithinAt

end KahlerRigidity.CheegerColding.HolomorphicImage
