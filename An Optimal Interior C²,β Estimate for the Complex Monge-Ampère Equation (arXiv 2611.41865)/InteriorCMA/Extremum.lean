import InteriorCMA.Viscosity
import PshLines.FirstPass.SmoothPshHessian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pointwise comparison of complex Hessians at a contact

At a local minimum every second directional derivative is nonnegative.
Apply this to a function and its complex-coordinate directions, then
use the coordinate realization of the Levi form.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Set Metric PshLines
open PshLines.FirstPass (ComplexModel complexHessian_dotProduct_mulVec_eq_leviForm)
open PshLines.FirstPass.MongeAmpere
open scoped Topology ComplexOrder
noncomputable section
namespace InteriorCMA

theorem second_nonneg_at_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) (v : E) :
    0 ≤ realHessian u x v v := by
  let p (s : ℝ) := x+s • v
  let f (s : ℝ) := u (p s)
  let d (s : ℝ) := fderiv ℝ u (p s) v
  have hp (s : ℝ) : HasDerivAt p v s := by
    simpa [p] using ((hasDerivAt_id s).smul_const v).const_add x
  have h0 : p 0 = x := by simp [p]
  have hd : HasDerivAt d (realHessian u x v v) 0 := by
    have hu' := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [← h0] at hu' ⊢
    have h := hu'.hasFDerivAt.comp_hasDerivAt 0 (hp 0)
    rw [realHessian_eq_fderiv]
    simpa only [map_zero,add_zero,Function.comp_def,d] using!
      h.clm_apply (hasDerivAt_const (0:ℝ) v)
  have hd0 : d 0 = 0 := by simp [d,h0,hm.fderiv_eq_zero]
  have hf0 : ContinuousAt f 0 := by
      have h : ContinuousAt u (p 0) := by rw [h0]; exact hu.continuousAt
      exact h.comp (hp 0).continuousAt
  by_contra! hneg
  have hlim : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    simpa only [h0] using (hp 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 ≤ f s ∧ ContinuousAt f s ∧ deriv f s < 0 := by
    filter_upwards [self_mem_nhdsWithin,hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg),
      hlim.eventually (hu.eventually (by norm_num)), hlim.eventually hm] with s hs h hs' hm'
    have hdiff : HasDerivAt f (d s) s :=
      (hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hp s)
    refine ⟨by simpa only [f,h0] using hm',hdiff.continuousAt,?_⟩
    rw [hdiff.deriv]
    rw [zero_add,hd0,sub_zero,smul_eq_mul] at h
    exact neg_of_mul_neg_right h (inv_pos.mpr (show 0 < s from hs)).le
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hcont : ContinuousOn f (Icc 0 r) := by
    intro s hs
    rcases hs.1.eq_or_lt with h|h
    · subst s; exact hf0.continuousWithinAt
    exact (hr' (show s ∈ Ioc 0 r from ⟨h,hs.2⟩)).2.1.continuousWithinAt
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 r) hcont (by
    rw [interior_Icc]
    exact fun s hs => (hr' (show s ∈ Ioc 0 r from ⟨hs.1,hs.2.le⟩)).2.2)
  exact not_lt_of_ge (hr' (right_mem_Ioc.mpr hr)).1
    (hanti (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr)

variable {n : ℕ} {u v : ComplexModel n → ℝ} {z : ComplexModel n}

theorem hessian_at_min (hu : ContDiffAt ℝ 2 u z) (hm : IsLocalMin u z) :
    (complexHessian u z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexHessian_isHermitian hu)
  intro w
  rw [complexHessian_dotProduct_mulVec_eq_leviForm hu w]
  apply Complex.nonneg_iff.mpr
  exact ⟨div_nonneg (add_nonneg (second_nonneg_at_min hu hm _) (second_nonneg_at_min hu hm _))
    (by norm_num),rfl⟩

theorem hessian_comparison (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (hm : IsLocalMin (fun y => u y - v y) z) :
    (complexHessian u z - complexHessian v z).PosSemidef := by
  have hneg : ContDiffAt ℝ 2 ((-1:ℝ) • v) z := contDiffAt_const.smul hv
  have he : (fun y => u y - v y) = u + (-1:ℝ) • v := by
    ext y; simp [sub_eq_add_neg]
  rw [he] at hm
  have h := hessian_at_min (u := u + (-1:ℝ) • v) (hu.add hneg) hm
  rw [complexHessian_add hu hneg, complexHessian_smul hv] at h
  simpa [sub_eq_add_neg] using h

end InteriorCMA
