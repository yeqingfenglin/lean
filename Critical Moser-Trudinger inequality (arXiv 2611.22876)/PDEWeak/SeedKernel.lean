import PDEWeak.MeanField
import KEBall.CegrellMollifier

/-!
# Derivative bounds for the radial mollifications

Rescaling the bounded input reduces the derivative estimates to a single
fixed kernel. Only the two derivatives of that kernel enter the constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Topology NNReal Convolution
open KEBall KEBall.BedfordTaylor PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.Regularization.HolomorphicPullback

noncomputable section

namespace PDEWeak.Seed

variable {n : ℕ}

/-- Mollification of the restriction of the input to the radius-three ball.
All the kernels used have radius at most one. -/
def regularize (V : ComplexModel n → ℝ) (j : ℕ) :=
  translationPairing volume ((closedBall 0 3).indicator V) (explicitRadialKernel 1 one_pos j)

private theorem gradient_bound {g k : ComplexModel n → ℝ}
    (hg : LocallyIntegrable g volume) {M : ℝ} (hM : 0 < M) (hgm : ∀ x, ‖g x‖ ≤ M)
    (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k) (z v : ComplexModel n) :
    ‖fderiv ℝ (translationPairing volume g k) z v‖ ≤
      (M * ∫ y, ‖fderiv ℝ k y‖) * ‖v‖ := by
  have hi : Integrable (fun x => ‖fderiv ℝ k x‖) volume :=
    (hk.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport (hs.fderiv ℝ).norm
  rw [fderiv_translationPairing hg hs (hk.of_le (by simp)), norm_neg, translationPairing]
  refine (norm_integral_le_of_norm_le (((hi.comp_sub_right z).const_mul M).mul_const ‖v‖)
    (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, mul_assoc M]
    exact mul_le_mul (hgm y) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hM.le
  · rw [integral_mul_const, integral_const_mul, integral_sub_right_eq_self (fun x => ‖fderiv ℝ k x‖) z]

private theorem integral_majorant {g b : ComplexModel n → ℝ}
    (hb : Integrable b volume) {M : ℝ} (hM : 0 < M) (hgm : ∀ x, ‖g x‖ ≤ M)
    (z : ComplexModel n) (a c : ℝ) {f : ComplexModel n → ℝ}
    (hle : ∀ y, ‖f y‖ ≤ b y * a * c) :
    ‖∫ x, g x * f (x - z)‖ ≤ (M * ∫ y, b y) * a * c := by
  refine (norm_integral_le_of_norm_le
    ((((hb.comp_sub_right z).const_mul M).mul_const a).mul_const c)
    (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, mul_assoc M, mul_assoc M]
    exact mul_le_mul (hgm y) (hle (y-z)) (norm_nonneg _) hM.le
  · rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_sub_right_eq_self]

private theorem integrable_norm_diff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexModel n → F}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    Integrable (fun x => ‖fderiv ℝ g x‖) volume :=
  (hg.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hs.fderiv ℝ).norm

private theorem diff_kernel_twice {k : ComplexModel n → ℝ} (hk : ContDiff ℝ ∞ k)
    (hs : HasCompactSupport k) :
    Integrable (fun x => ‖fderiv ℝ (fderiv ℝ k) x‖) volume := by
  have hk2 : ContDiff ℝ 2 k := hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact integrable_norm_diff (g := fderiv ℝ k)
    (hk2.fderiv_right (by norm_num)) (hs.fderiv ℝ)

private theorem hessian_eval {k : ComplexModel n → ℝ} (v w y : ComplexModel n) :
    ‖PshLines.realHessian k y v w‖ ≤ ‖fderiv ℝ (fderiv ℝ k) y‖ * ‖v‖ * ‖w‖ := by
  rw [PshLines.realHessian_eq_fderiv]
  let T := fderiv ℝ (fderiv ℝ k) y
  exact ((T v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg w))

private theorem second_derivative_bound {g k : ComplexModel n → ℝ}
    (hg : LocallyIntegrable g volume) {M : ℝ} (hM : 0 < M) (hgm : ∀ x, ‖g x‖ ≤ M)
    (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k) (z v w : ComplexModel n) :
    ‖PshLines.realHessian (translationPairing volume g k) z v w‖ ≤
      (M * ∫ y, ‖fderiv ℝ (fderiv ℝ k) y‖) * ‖v‖ * ‖w‖ := by
  rw [realHessian_translationPairing hg hs (hk.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
  exact integral_majorant (diff_kernel_twice hk hs) hM hgm z ‖v‖ ‖w‖
    (f := fun y => PshLines.realHessian k y v w) (hessian_eval v w)

/-- Polynomial derivative growth in the reciprocal radius. -/
theorem derivative_bounds {V : ComplexModel n → ℝ} (hv : Continuous V)
    {M : ℝ} (hM : 0 < M) (hVM : ∀ x, ‖(closedBall 0 3).indicator V x‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ x : E n,
      ‖fderiv ℝ (regularize V j ∘ complexCoordinates n) x‖ ≤ C * ((j : ℝ) + 1) ∧
      ‖KEBall.realHessian (regularize V j ∘ complexCoordinates n) x‖ ≤ C * ((j : ℝ) + 1)^2 := by
  let k := explicitRadialKernel (n := n) 1 one_pos 0
  have hk : ContDiff ℝ ∞ k := explicitRadialKernel_contDiff 1 one_pos 0
  have hs : HasCompactSupport k := explicitRadialKernel_hasCompactSupport 1 one_pos 0
  let A := M * ∫ y, ‖fderiv ℝ k y‖
  let B := M * ∫ y, ‖fderiv ℝ (fderiv ℝ k) y‖
  let C := max 1 (max A B)
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  have hA : A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB : B ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC, fun j x => ?_⟩
  let q : ℝ := (j : ℝ) + 1
  have hq : 0 < q := by dsimp [q]; positivity
  let S : ComplexModel n → ComplexModel n := fun z => q⁻¹ • z
  let f := (closedBall 0 3).indicator V
  let g := f ∘ S
  have hS : Continuous S := by unfold S; fun_prop
  have hg : LocallyIntegrable g volume := by
    have he : g = (S ⁻¹' closedBall 0 3).indicator (V ∘ S) := by
      funext y
      by_cases h : S y ∈ closedBall (0 : ComplexModel n) 3 <;>
        simp [g, f, mem_preimage, h]
    rw [he]
    exact (hv.comp hS).locallyIntegrable.indicator (hS.measurable measurableSet_closedBall)
  have hgm : ∀ y, ‖g y‖ ≤ M := fun y => hVM (S y)
  let P := translationPairing volume g k
  have hP : ContDiff ℝ ∞ P := contDiff_translationPairing hg hs hk
  let D : E n →L[ℝ] ComplexModel n :=
    q • (complexCoordinates n).toContinuousLinearEquiv.toContinuousLinearMap
  have hD (v : E n) : ‖D v‖ = q * ‖v‖ := by
    change ‖q • complexCoordinates n v‖ = _
    rw [norm_smul, Real.norm_of_nonneg hq.le, LinearIsometryEquiv.norm_map]
  have he : regularize V j ∘ complexCoordinates n = P ∘ D := by
    funext y
    let z := complexCoordinates n y
    change translationPairing volume f (explicitRadialKernel 1 one_pos j) z =
      translationPairing volume g (explicitRadialKernel 1 one_pos 0) (q • z)
    rw [translationPairing_explicitRadialKernel_scale f 1 one_pos 0 j,
      translationPairing_explicitRadialKernel_scale g 1 one_pos 0 0]
    simp only [Nat.cast_zero, zero_add, div_one, inv_one, one_smul, g,
      Function.comp_apply, S, smul_add, inv_smul_smul₀ hq.ne']
    rfl
  rw [he]
  constructor
  · rw [((hP.differentiable (by simp) (D x)).hasFDerivAt.comp x D.hasFDerivAt).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.comp_apply]
    refine (gradient_bound hg hM hgm hk hs (D x) (D v)).trans ?_
    change A * ‖D v‖ ≤ C * q * ‖v‖
    rw [hD, ← mul_assoc]
    gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hess : KEBall.realHessian (P ∘ D) x v w =
        PshLines.realHessian P (D x) (D v) (D w) := by
      simpa only [zero_add, PshLines.realHessian_eq_fderiv, KEBall.realHessian,
        Function.comp_def] using
        PshLines.realHessian_comp_affine (hP.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) D 0 x v w
    rw [hess]
    refine (second_derivative_bound hg hM hgm hk hs (D x) (D v) (D w)).trans ?_
    change B * ‖D v‖ * ‖D w‖ ≤ C * q^2 * ‖v‖ * ‖w‖
    rw [hD, hD]
    calc
      _ = B * q^2 * ‖v‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr

end PDEWeak.Seed

