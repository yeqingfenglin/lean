import PDEWeak.FrozenMatrix

/-!
# Restoring the target determinant by a quadratic correction
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set InteriorCMA
open scoped ComplexOrder RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.LLZPrepare

variable {n : ℕ} {w : ComplexModel n → ℝ} {x : ComplexModel n} {a d : ℝ}
local notation "X" => ComplexModel n

def corrected (a : ℝ) (w : X → ℝ) : X → ℝ := w + a • (fun z => ‖z‖^2)

theorem corrected_smooth (hw : ContDiff ℝ 2 w) (a : ℝ) : ContDiff ℝ 2 (corrected a w) :=
  hw.add ((contDiff_norm_sq ℝ).const_smul a)

theorem corrected_det (hn : 0 < n) (hw : ContDiff ℝ 2 w)
    (hp : (complexHessian w x).PosSemidef) (hd : 0 ≤ d)
    (hdet : d ^ n ≤ (complexHessian w x).det.re) (ha : 0 < a) :
    (complexHessian (corrected a w) x).PosDef ∧
      (d+a)^n ≤ (complexHessian (corrected a w) x).det.re := by
  have hq : ContDiffAt ℝ 2 (fun z : X => ‖z‖^2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℝ 2 (a • (fun z : X => ‖z‖^2)) x := hq.const_smul a
  have he : complexHessian (corrected a w) x = complexHessian w x + a • (1 : Herm n) := by
    rw [corrected, complexHessian_add hw.contDiffAt hc,
      complexHessian_smul hq,complexHessian_norm_sq]
    rfl
  rw [he]
  exact ⟨Matrix.PosDef.posSemidef_add hp (Matrix.PosDef.one.smul ha),
    det_floor_add_scalar hn hp hd hdet ha⟩

theorem corrected_error (w : X → ℝ) (ha : 0 ≤ a) (hx : x ∈ closedBall (0:X) 1) :
    |corrected a w x - w x| ≤ a := by
  change |w x + a * ‖x‖^2 - w x| ≤ a
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ha (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))

private theorem corrected_grad_eq (hw : ContDiff ℝ 2 w) (a : ℝ) (x : X) :
    fderiv ℝ (corrected a w) x = fderiv ℝ w x + (a*2) • innerSL ℝ x := by
  have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [corrected, fderiv_add (hw.differentiable (by norm_num) x)
    (hq.differentiableAt.const_smul a), fderiv_const_smul_field, Pi.smul_apply,
    hq.fderiv, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]

theorem corrected_grad (hw : ContDiff ℝ 2 w) (ha : 0 ≤ a) (hx : x ∈ closedBall (0:X) 1) :
    ‖fderiv ℝ (corrected a w) x‖ ≤ ‖fderiv ℝ w x‖ + a*2 := by
  rw [corrected_grad_eq hw]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  exact ((innerSL ℝ).le_opNorm x).trans (mul_le_one₀ (norm_innerSL_le ℝ)
    (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))

private def form (n : ℕ) : Bilinear n := innerSL ℝ

private theorem corrected_hess_eq (hw : ContDiff ℝ 2 w) (a : ℝ) (x : X) :
    fderiv ℝ (fderiv ℝ (corrected a w)) x =
      fderiv ℝ (fderiv ℝ w) x + (a*2) • form n := by
  have hw' := (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hd : fderiv ℝ (corrected a w) = fderiv ℝ w +
      fun y => (a*2) • innerSL ℝ y := funext (corrected_grad_eq hw a)
  rw [hd]
  exact (hw'.hasFDerivAt.add ((form n).hasFDerivAt.const_smul (a*2))).fderiv

private theorem norm_add_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E) (h : ‖G‖ ≤ 1) (ha : 0 ≤ a) : ‖F + a • G‖ ≤ ‖F‖ + a := by
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ?_
  rw [norm_smul,Real.norm_of_nonneg ha]
  exact mul_le_of_le_one_right ha h

theorem corrected_hess (hw : ContDiff ℝ 2 w) (ha : 0 ≤ a) (x : X) :
    ‖fderiv ℝ (fderiv ℝ (corrected a w)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ w) x‖ + a*2 := by
  rw [corrected_hess_eq hw]
  exact norm_add_form (fderiv ℝ (fderiv ℝ w) x) (form n)
    (norm_innerSL_le (E := X) ℝ) (by positivity)

theorem corrected_lip (hw : ContDiff ℝ 2 w) (a : ℝ) (x y : X) :
    fderiv ℝ (fderiv ℝ (corrected a w)) y - fderiv ℝ (fderiv ℝ (corrected a w)) x =
      fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) x := by
  rw [corrected_hess_eq hw,corrected_hess_eq hw,add_sub_add_right_eq_sub]

end PDEWeak.LLZPrepare
