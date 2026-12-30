import KahlerRigidity.FlatCoveringLine
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The inverse of an injective holomorphic chart in equal dimensions

An open set in the target contains a regular value by the equal-dimensional
Sard lemma. Lines through the center meeting such values have a holomorphic
inverse on a punctured disk, since the cube of the pulled-back Jacobian has
isolated zeros there. Removal of the singularity shows that every such
direction belongs to the range of the differential at the center. This
range contains a nonempty open set and hence is the full vector space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter Metric MeasureTheory
open scoped Topology

namespace KahlerRigidity.CheegerColding.HolomorphicImage

open private jac jac_ne_zero_iff analytic_jac from KahlerRigidity.CheegerColding.HolomorphicImageCritical
open private inverse_regular from KahlerRigidity.FlatCoveringLine

variable {n : ℕ} {e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)}
local notation "C" => (Fin n → ℂ)

/-- An open subset of the target cannot consist entirely of critical values. -/
private theorem regular_value (he : AnalyticOnNhd ℂ e e.source)
    {U : Set C} (ho : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ e.target) :
    ∃ y ∈ U, jac e (e.symm y) ≠ 0 := by
  by_contra! h
  let S := e.symm '' U
  have hS : S ⊆ e.source := image_subset_iff.mpr fun y hy => e.map_target (hs hy)
  have hzero : volume (e '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun x => (fderiv ℂ e x).restrictScalars ℝ) volume
    · intro x hx
      exact ((he _ (hS hx)).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · rintro _ ⟨y,hy,rfl⟩
      let A := fderiv ℂ e (e.symm y)
      change LinearMap.det (A.restrictScalars ℝ).toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
      have hz := h y hy
      unfold jac at hz
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot] at hz
      exact hz
  have hsub : U ⊆ e '' S := fun y hy => ⟨e.symm y,⟨y,hy,rfl⟩,e.right_inv (hs hy)⟩
  exact (ho.measure_pos volume hne).ne' (measure_mono_null hsub hzero)

/-- A direction whose line meets a regular value lies in the range of
the differential at the center, even when regularity there is unknown. -/
private theorem direction_mem_range (he : AnalyticOnNhd ℂ e e.source)
    {y v : C} (hl : ∀ t : ℂ, ‖t‖ < 2 → y + t • v ∈ e.target)
    (hn : jac e (e.symm (y + v)) ≠ 0) :
    v ∈ LinearMap.range (fderiv ℂ e (e.symm y)).toLinearMap := by
  let l := fun t : ℂ => y + t • v
  let F := fun t => (jac e (e.symm (l t)))^3
  let U := ball (0:ℂ) 2
  have h0 : (0:ℂ) ∈ U := mem_ball_self (by norm_num)
  have h1 : (1:ℂ) ∈ U := by simp [U]
  have ht (t) (h : t ∈ U) : l t ∈ e.target := hl t (by simpa [U] using h)
  have hF : AnalyticOnNhd ℂ F U := (analytic_jac_line he y v).mono ht
  have hne : ∀ᶠ t in 𝓝[≠] (0:ℂ), F t ≠ 0 := by
    rcases (hF 0 h0).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have heq : Set.EqOn F (fun _ => 0) U :=
        hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball (0:ℂ) 2).isPreconnected h0 h
      exact False.elim (hn (by simpa [F,l] using heq h1))
    · exact h
  have hd (t) : HasDerivAt l v t := by
    simpa only [l,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
  have hU : ∀ᶠ t in 𝓝 (0:ℂ), t ∈ U := isOpen_ball.eventually_mem h0
  have hg : AnalyticAt ℂ (e.symm ∘ l) 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hne, hU.filter_mono nhdsWithin_le_nhds] with t hnt hut
      obtain ⟨L,_,hg⟩ := inverse_regular he (ht _ hut) (by
        intro h; exact hnt (by simp [F,h]))
      exact (hg.comp_hasDerivAt t (hd t)).differentiableAt
    · exact (e.symm.continuousAt (ht _ h0)).comp (hd 0).continuousAt
  have hcomp := (he _ (e.map_target (ht _ h0))).differentiableAt.hasFDerivAt.comp_hasDerivAt
    0 hg.differentiableAt.hasDerivAt
  have heq : l =ᶠ[𝓝 0] e ∘ e.symm ∘ l :=
    hU.mono fun t hut => (e.right_inv (ht _ hut)).symm
  have hh := (hcomp.congr_of_eventuallyEq heq).unique (hd 0)
  have hly : l 0 = y := by simp [l]
  rw [hly] at hh
  exact ⟨_,hh⟩

/-- In equal finite dimensions a holomorphic local homeomorphism has
invertible differential. -/
theorem invertible_of_holomorphic_homeomorph (he : AnalyticOnNhd ℂ e e.source)
    {y : C} (hy : y ∈ e.target) : (fderiv ℂ e (e.symm y)).IsInvertible := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp e.open_target y hy
  have hsmall : ball y (r/2) ⊆ e.target :=
    (ball_subset_ball (by linarith : r/2 ≤ r)).trans hu
  obtain ⟨z,hz,hreg⟩ := regular_value he isOpen_ball
    (nonempty_ball.mpr (by positivity)) hsmall
  let A := (fderiv ℂ e (e.symm y)).toLinearMap
  have hsur : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    have : NeBot (𝓝[{x : ℂ | IsUnit x}] 0) := by
      simp only [isUnit_iff_ne_zero]
      exact (inferInstance : NeBot (𝓝[≠] (0:ℂ)))
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨z-y,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hshift : ContinuousAt (fun v : C => y+v) (z-y) := continuousAt_const.add continuousAt_id
    have hshift' : Tendsto (fun v : C => y+v) (𝓝 (z-y)) (𝓝 z) := by
      simpa using hshift.tendsto
    have hcont : ContinuousAt (fun w => jac e (e.symm w)) z :=
      (analytic_jac (he _ (e.map_target (hsmall hz)))).continuousAt.comp
        (e.symm.continuousAt (hsmall hz))
    filter_upwards [hshift'.eventually (isOpen_ball.eventually_mem hz),
      hshift'.eventually (hcont.eventually_ne hreg)] with v hv hnv
    refine direction_mem_range he ?_ hnv
    intro t ht
    apply hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at hv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) (by linarith)
  let L := LinearEquiv.ofBijective A ⟨LinearMap.injective_iff_surjective.mpr hsur,hsur⟩
  exact ⟨L.toContinuousLinearEquiv,rfl⟩

/-- The inverse of a holomorphic homeomorphism between open complex
coordinate domains is holomorphic on the whole target. -/
theorem differentiableAt_inverse_of_holomorphic (he : AnalyticOnNhd ℂ e e.source)
    {y : C} (hy : y ∈ e.target) : DifferentiableAt ℂ e.symm y := by
  obtain ⟨L,_,hg⟩ := inverse_regular he hy
    (jac_ne_zero_iff.mpr (invertible_of_holomorphic_homeomorph he hy))
  exact hg.differentiableAt

end KahlerRigidity.CheegerColding.HolomorphicImage
