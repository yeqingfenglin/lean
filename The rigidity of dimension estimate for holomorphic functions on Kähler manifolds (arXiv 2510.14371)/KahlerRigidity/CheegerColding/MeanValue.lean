import KahlerRigidity.CheegerColding.RealPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Liouville theorem from a mean-value identity

An entire Euclidean function reproduced by one smooth averaging kernel at
all large radii is smooth and obeys interior derivative estimates of every
order. This uses differentiation of the kernel in the convolution, so the
hypothesis contains no derivatives of the function itself.
-/

noncomputable section

namespace KahlerRigidity.CheegerColding

open MeasureTheory ContinuousLinearMap Filter MvPolynomial
open scoped Convolution ContDiff

variable {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → ℂ}

local notation "Y" => EuclideanSpace ℝ (Fin k)

/-- A smooth mean-value identity, expressed in unit-scale variables.
Only one kernel is used at every scale and center. -/
def SmoothMeanValue (F : Y → ℂ) : Prop :=
  Continuous F ∧ ∃ χ : Y → ℝ, ContDiff ℝ ∞ χ ∧
    tsupport χ ⊆ Metric.closedBall 0 1 ∧
    ∀ R : ℝ, 1 ≤ R → ∀ z : Y, F (R • z) = ∫ t : Y, χ t • F (R • (z - t))

private theorem compact_of_unit_support {A : Type} [NormedAddCommGroup A] {χ : Y → A}
    (hs : tsupport χ ⊆ Metric.closedBall 0 1) : HasCompactSupport χ :=
  (isCompact_closedBall (0 : Y) 1).of_isClosed_subset (isClosed_tsupport χ) hs

/-- A uniform localized bound for any order of derivative of a convolution.
The target of the kernel and the output space vary in the induction step. -/
private theorem kernel_estimate {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] ℂ →L[ℝ] B)
    {χ : Y → A} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Metric.closedBall 0 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Y → ℂ, Continuous g → ∀ z : Y, ∀ M : ℝ,
      (∀ t : Y, ‖t‖ ≤ 1 → ‖g (z - t)‖ ≤ M) →
      ‖iteratedFDeriv ℝ n (χ ⋆[L, volume] g) z‖ ≤ C * M := by
  induction n generalizing A B with
  | zero =>
    have hi := (L.integrable_comp (hχ.continuous.integrable_of_hasCompactSupport
      (μ := volume) (compact_of_unit_support hs))).norm
    refine ⟨∫ t : Y, ‖L (χ t)‖, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
    intro g _ z M hM
    rw [norm_iteratedFDeriv_zero, convolution_def, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.mul_const M) (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ tsupport χ
    · refine ((L (χ t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM t ?_) (norm_nonneg _))
      simpa [Metric.mem_closedBall] using hs ht
    · simp [image_eq_zero_of_notMem_tsupport ht]
  | succ n ih =>
    have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
    obtain ⟨C,hC,hb⟩ := ih (L.precompL Y) hχ' ((tsupport_fderiv_subset ℝ).trans hs)
    refine ⟨C,hC,fun g hg z M hM => ?_⟩
    have he : fderiv ℝ (χ ⋆[L, volume] g) = (fderiv ℝ χ ⋆[L.precompL Y, volume] g) := by
      funext x
      exact ((compact_of_unit_support hs).hasFDerivAt_convolution_left L
        (hχ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hg.locallyIntegrable x).fderiv
    rw [← norm_iteratedFDeriv_fderiv, he]
    exact hb g hg z M hM

theorem SmoothMeanValue.contDiff (h : SmoothMeanValue F) : ContDiff ℝ ∞ F := by
  obtain ⟨hf,χ,hχ,hs,hm⟩ := h
  have he : F = (χ ⋆[lsmul ℝ ℝ, volume] F) := by
    funext z
    simpa only [one_smul,convolution_def,lsmul_apply] using hm 1 le_rfl z
  rw [he]
  exact (compact_of_unit_support hs).contDiff_convolution_left _ hχ hf.locallyIntegrable

private theorem norm_scaled_derivative (hf : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : 0 < R) (z : Y) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : Y => F (R • y)) z‖ =
      R^n * ‖iteratedFDeriv ℝ n F (R • z)‖ := by
  let l := R • (ContinuousLinearMap.id ℝ Y)
  have he : iteratedFDeriv ℝ n (F ∘ l) z = R^n • iteratedFDeriv ℝ n F (R • z) := by
    rw [l.iteratedFDeriv_comp_right hf _ (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
    apply ContinuousMultilinearMap.ext
    intro m
    change iteratedFDeriv ℝ n F (R • z) (fun i => R • m i) = R^n • _
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  change ‖iteratedFDeriv ℝ n (F ∘ l) z‖ = _
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le _)]

theorem SmoothMeanValue.estimate (h : SmoothMeanValue F) (d : ℕ) :
    InteriorDerivativeBound d F := by
  have hd := h.contDiff
  obtain ⟨hf,χ,hχ,hs,hm⟩ := h
  obtain ⟨C,hC,hb⟩ := kernel_estimate (lsmul ℝ ℝ (E := ℂ)) hχ hs (d+1)
  refine ⟨C,hC,fun x R M hR _ hM => ?_⟩
  let g := fun z : Y => F (R • z)
  let z := R⁻¹ • x
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hzx : R • z = x := smul_inv_smul₀ hr.ne' x
  have he : g = (χ ⋆[lsmul ℝ ℝ, volume] g) := funext (hm R hR)
  have hlocal (t : Y) (ht : ‖t‖ ≤ 1) : ‖g (z - t)‖ ≤ M := by
    apply hM
    rw [smul_sub,hzx,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ht
  have hu := hb g (hf.comp (continuous_id.const_smul R)) z M hlocal
  rw [← he, norm_scaled_derivative hd hr, hzx, mul_comm] at hu
  exact (le_div_iff₀ (pow_pos hr _)).mpr hu

/-- The scalar Liouville conclusion from growth and the mean-value identity alone. -/
theorem SmoothMeanValue.polynomial {d : ℕ} (h : SmoothMeanValue F)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M * (2 + ‖x‖)^d) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ x : Y, eval (fun j => (x j : ℂ)) P = F x :=
  real_polynomial_of_growth (h.contDiff.of_le (by exact_mod_cast (le_top : ((d+1 : ℕ) : ℕ∞) ≤ ⊤))) hg (h.estimate d)

end KahlerRigidity.CheegerColding
