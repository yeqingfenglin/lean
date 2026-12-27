import PDEWeak.LLZSolveDensity
import PDEWeak.LLZSolveBounds
import KEBall.BedfordTaylorSmoothMeasure

/-!
# Smooth auxiliary solutions with a central constant density

The global real Hessian bound is polynomial in the Lipschitz scale
divided by the allowed density error. Its coefficient and exponent are
chosen before the density, the plateau value and the tolerance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
open Metric Set KEBall.BedfordTaylor
open KEBall (complexCoordinates)
open scoped ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
open LLZ

variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem solve_hessian_coordinates {w : KEBall.E n → ℝ} (hw : ContDiff ℝ ∞ w)
    (x : X) :
    ‖fderiv ℝ (fderiv ℝ (w ∘ (complexCoordinates n).symm)) x‖ ≤
      ‖KEBall.realHessian w ((complexCoordinates n).symm x)‖ := by
  let e := (complexCoordinates n).symm
  let D := e.toContinuousLinearEquiv.toContinuousLinearMap
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (KEBall.realHessian w (e x)))
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (KEBall.realHessian w (e x)))
  intro z hz
  have hh : fderiv ℝ (fderiv ℝ (w ∘ e)) x v z =
      KEBall.realHessian w (e x) (e v) (e z) := by
    change fderiv ℝ (fderiv ℝ (w ∘ D)) x v z = KEBall.realHessian w (D x) (D v) (D z)
    simpa only [zero_add,PshLines.realHessian_eq_fderiv,KEBall.realHessian,Function.comp_def]
      using PshLines.realHessian_comp_affine
        (hw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) D 0 x v z
  rw [hh]
  have ht := ((KEBall.realHessian w (e x) (e v)).le_opNorm (e z)).trans
    (mul_le_mul_of_nonneg_right ((KEBall.realHessian w (e x)).le_opNorm (e v)) (norm_nonneg _))
  rw [e.norm_map,e.norm_map,hv,hz,mul_one,mul_one] at ht
  exact ht

/-- Solve the smooth zero-boundary problem with the required one-sided
density approximation and the prescribed plateau. -/
theorem llz_solve (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ K b δ : ℝ, 1 ≤ K → m ≤ b → 0 < δ → δ ≤ 1 →
      ∀ g : X → ℝ, (∀ x ∈ closedBall (0:X) 1, b ≤ g x ∧ g x ≤ K) →
      (∀ x ∈ closedBall (0:X) 1, ∀ y ∈ closedBall (0:X) 1,
        |g x - g y| ≤ K * dist y x) →
      (∀ x ∈ closedBall (0:X) (3/8), g x = b) →
      ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ (∀ x ∈ sphere (0:X) 1, v x = 0) ∧
        (∀ x ∈ ball (0:X) 1, (complexHessian v x).PosDef) ∧
        (∀ x ∈ ball (0:X) (1/4), (complexHessian v x).det.re = b) ∧
        (∀ x ∈ ball (0:X) 1, x ∉ ball 0 (1/2) → g x ≤ (complexHessian v x).det.re) ∧
        (∀ x ∈ ball (0:X) 1, b ≤ (complexHessian v x).det.re ∧
          (complexHessian v x).det.re ≤ g x + δ) ∧
        (∀ x ∈ ball (0:X) 1, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C*(K/δ)^N) := by
  obtain ⟨A,hA,hq⟩ := smoothLog_bounds n (show 0 < 2+|Real.log m| by positivity)
  obtain ⟨C,hC,N,hsolve⟩ := smooth_solve hn hm hA
  refine ⟨C,hC,N,?_⟩
  intro K b δ hK hb hδ hδ' g hg hl hp
  have ht := ratio_ge_one hK hδ hδ'
  have hk := one_pos.trans_le hK
  obtain ⟨V,hV,hM,hcore,hout,hall⟩ := log_data hm hK hb hδ hδ' hg hl hp
  obtain ⟨hs,hd,hd2⟩ := hq _ ht V hV hM
  let e := complexCoordinates n
  let p := smoothLog (16*(K/δ)) V ∘ e
  have hden (z : KEBall.E n) (hz : z ∈ KEBall.unitBall n) :
      m ≤ Real.exp (p z) ∧ Real.exp (p z) ≤ 2*(K/δ) := by
    have hz' : e z ∈ ball (0:X) 1 :=
      mem_ball_zero_iff.mpr ((e.norm_map z).trans_lt (mem_ball_zero_iff.mp hz))
    have ht' := le_div_self hk.le hδ hδ'
    exact ⟨hb.trans (hall _ hz').1, (hall _ hz').2.trans
      (by linarith [(hg _ (ball_subset_closedBall hz')).2])⟩
  obtain ⟨w,hw,hzero,hwpos,heq,hbound⟩ := hsolve _ ht p hs hden hd hd2
  let v := w ∘ e.symm
  have hmem (x : X) (hx : x ∈ ball (0:X) 1) : e.symm x ∈ KEBall.unitBall n :=
    mem_ball_zero_iff.mpr ((e.symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  have he (x : X) : complexHessian v x = KEBall.complexHessian w (e.symm x) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      complexHessian_coordinates (hw.contDiffAt (x := (complexCoordinates n).symm x))
  have hdet (x : X) (hx : x ∈ ball (0:X) 1) :
      (complexHessian v x).det.re = Real.exp (smoothLog (16*(K/δ)) V x) := by
    rw [he,heq _ (hmem x hx),show p (e.symm x) = _ from
      congrArg (smoothLog (16*(K/δ)) V) (e.apply_symm_apply x)]
  refine ⟨v,hw.comp e.symm.toContinuousLinearEquiv.contDiff,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact hzero _ (mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map x).trans (mem_sphere_zero_iff_norm.mp hx)))
  · intro x hx
    rw [he]
    exact hwpos _ (hmem x hx)
  · intro x hx
    exact (hdet x (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx)).trans (hcore x hx)
  · intro x hx ho
    rw [hdet x hx]
    exact hout x hx ho
  · intro x hx
    rw [hdet x hx]
    exact hall x hx
  intro x hx
  exact (solve_hessian_coordinates hw x).trans
    (hbound _ (ball_subset_closedBall (hmem x hx)))

end PDEWeak
