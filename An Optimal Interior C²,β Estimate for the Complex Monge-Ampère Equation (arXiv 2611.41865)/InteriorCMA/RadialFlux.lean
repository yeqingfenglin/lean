import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PshLines.FirstPass.MongeAmpere

/-!
# Radial integration by parts

The derivative of the cutoff along a basis vector is a scalar multiple
of its inner product with the radius vector. The orthonormal expansion
then combines all the derivatives into the radial one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Laplacian InnerProductSpace
open scoped RealInnerProductSpace

namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem radial_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (v x : E) :
    fderiv ℝ (fun y : E => χ (‖y‖^2)) x v =
      2 * deriv χ (‖x‖^2) * ⟪v, x⟫ := by
  have he := ((hχ.differentiable one_ne_zero (‖x‖^2)).hasDerivAt).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show (fun y : E => χ (‖y‖^2)) = χ ∘ (fun y : E => ‖y‖^2) from rfl, he.fderiv]
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply,
    innerSL_apply_apply]
  rw [real_inner_comm v x]
  ring

private theorem second_direction {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hd : HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    simpa using h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [iteratedFDeriv_two_apply, hd.fderiv]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The integration by parts identity for a radial test. Compact support
is imposed only on the cutoff, and no boundary regularity is required. -/
theorem radial_ibp {f : E → ℝ} (hf : ContDiff ℝ 2 f) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport (fun x : E => χ (‖x‖ ^ 2))) :
    (∫ x : E, χ (‖x‖ ^ 2) * (Δ f x)) =
      ∫ x : E, -2 * deriv χ (‖x‖ ^ 2) * (fderiv ℝ f x x) := by
  let b := stdOrthonormalBasis ℝ E
  let w := fun x : E => χ (‖x‖^2)
  let D := fun v x : E => fderiv ℝ f x v
  have hw : ContDiff ℝ 1 w := hχ.comp (contDiff_norm_sq ℝ)
  have hD (v : E) : ContDiff ℝ 1 (D v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let F := fun v x : E => w x * fderiv ℝ (D v) x v
  let G := fun v x : E => fderiv ℝ w x v * D v x
  have hi (v : E) : Integrable (F v) := by
    have h : Continuous (fun x => fderiv ℝ (D v) x v) :=
      (((hD v).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    exact (hw.continuous.mul h).integrable_of_hasCompactSupport hc.mul_right
  have hj (v : E) : Integrable (G v) := by
    have h : Continuous (fun x => fderiv ℝ w x v) :=
      ((hw.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    exact (h.mul (hD v).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_right
  have he (v : E) : (∫ x, F v x) = -∫ x, G v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) (f := w) (g := D v)
      (hj v) (hi v)
      ((hw.continuous.mul (hD v).continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hw.differentiable one_ne_zero x)
      (fun x _ => (hD v).differentiable one_ne_zero x)
  have hF (x : E) : χ (‖x‖ ^ 2) * Δ f x = ∑ i, F (b i) x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (w x * ·) (second_direction hf (b i) x)
  have hG (x : E) :
      ∑ i, G (b i) x = 2 * deriv χ (‖x‖^2) * fderiv ℝ f x x := by
    have hsum : ∑ i, ⟪b i, x⟫ * D (b i) x = fderiv ℝ f x x := by
      have h := congrArg (fderiv ℝ f x) (b.sum_repr' x)
      simpa only [map_sum, map_smul, smul_eq_mul, D] using h
    simp only [G, w, radial_deriv hχ, mul_assoc, ← Finset.mul_sum, hsum]
  simp_rw [hF]
  rw [integral_finsetSum _ (fun i _ => hi _)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hj (b i)),
    ← integral_neg]
  simp_rw [hG, neg_mul]

open PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (coordinateVector complexHessian complexHessian_diagonal_re)

private def coordPair {n : ℕ} : Fin n ⊕ Fin n → ComplexModel n :=
  Sum.elim coordinateVector (fun i => Complex.I • coordinateVector i)

private theorem coordPair_orthonormal (n : ℕ) : Orthonormal ℝ (coordPair (n := n)) := by
  have h : Orthonormal ℂ (coordinateVector (n := n)) := EuclideanSpace.orthonormal_single
  have hc := orthonormal_iff_ite.mp h
  have hr (x y : ComplexModel n) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ)]
    rfl
  rw [orthonormal_iff_ite]
  rintro (i | i) (j | j) <;> rw [hr] <;>
    by_cases hij : i = j <;>
    simp [coordPair, inner_smul_left, inner_smul_right, hc, hij, h.1, norm_smul]

/-- The real Laplacian is four times the real trace of the complex
Hessian in the coordinate convention used by PshLines. -/
theorem laplacian_trace {n : ℕ} {u : ComplexModel n → ℝ} (hu : ContDiff ℝ 2 u)
    (x : ComplexModel n) : Δ u x = 4 * (complexHessian u x).trace.re := by
  have hd : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ (ComplexModel n) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel, two_mul]
  let b := OrthonormalBasis.mk (coordPair_orthonormal n)
    ((coordPair_orthonormal n).linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [b, OrthonormalBasis.coe_mk, Fintype.sum_sum_type, coordPair,
    Sum.elim_inl, Sum.elim_inr, Matrix.trace, Matrix.diag_apply, Complex.re_sum,
    complexHessian_diagonal_re, leviForm, realHessian, second_direction hu, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end InteriorCMA
