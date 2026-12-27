import InteriorCMA.Smooth
import InteriorCMA.Radial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrating a radial cutoff to test the distributional Laplacian

Writing q for squared distance, take P(q) = ∫₁^q f with −1 ≤ f ≤ 0
and f = 0 on [1, ∞). Differentiating the rescaled radial density
−r⁻ᵈf(q/r²) in the radius gives a positive multiple of ΔP(q/r²).
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Density
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Profile (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  low : ∀ q, -1 ≤ f q
  high : ∀ q, f q ≤ 0
  zero : ∀ q, 1 ≤ q → f q = 0

def cutoff (j : ℕ) (q : ℝ) := -Real.smoothTransition (j*(1-q))

theorem cutoff_profile (j : ℕ) : Profile (cutoff j) := by
  refine ⟨?_,fun q => neg_le_neg (Real.smoothTransition.le_one _),
    fun q => neg_nonpos.mpr (Real.smoothTransition.nonneg _),?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ => j*(1-q)))).neg
  · intro q hq
    unfold cutoff
    rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (by linarith)),neg_zero]

def intProfile (f : ℝ → ℝ) (q : ℝ) := ∫ r in (1:ℝ)..q, f r

def test (f : ℝ → ℝ) (y : E) := intProfile f (‖y‖^2)

variable {f : ℝ → ℝ}

theorem int_deriv (hf : ContDiff ℝ ∞ f) (q : ℝ) : HasDerivAt (intProfile f) (f q) q :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
    hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Profile.test_smooth (hf : Profile f) : ContDiff ℝ ∞ (test (E := E) f) := by
  have h : ContDiff ℝ ∞ (intProfile f) := by
    rw [contDiff_infty_iff_deriv, show deriv (intProfile f) = f from
      funext fun q => (int_deriv hf.smooth q).deriv]
    exact ⟨fun q => (int_deriv hf.smooth q).differentiableAt, hf.smooth⟩
  exact h.comp (contDiff_id.norm_sq ℝ)

theorem Profile.outside (hf : Profile f) {q : ℝ} (hq : 1 ≤ q) :
    intProfile f q = 0 := by
  have he : (∫ _ : ℝ in (1:ℝ)..q, (0:ℝ)) = 0 := by simp
  unfold intProfile
  rw [← he]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hq] at hz
  exact hf.zero _ hz.1

theorem Profile.inside (hf : Profile f) {q : ℝ} (hq : q ≤ 1) :
    0 ≤ intProfile f q ∧ intProfile f q ≤ 1-q := by
  unfold intProfile
  rw [intervalIntegral.integral_symm]
  have hi := hf.smooth.continuous.intervalIntegrable (μ := volume) q 1
  have h1 := intervalIntegral.integral_mono_on hq hi
    (intervalIntegrable_const (c := (0:ℝ))) (fun z _ => hf.high z)
  have h2 := intervalIntegral.integral_mono_on hq
    (intervalIntegrable_const (c := (-1:ℝ))) hi (fun z _ => hf.low z)
  simp [intervalIntegral.integral_const] at h1 h2
  constructor <;> linarith

theorem Profile.nonneg (hf : Profile f) (q : ℝ) : 0 ≤ intProfile f q := by
  rcases le_total q 1 with h|h
  · exact (hf.inside h).1
  · exact (hf.outside h).ge

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_first {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y : E) :
    fderiv ℝ (test f) y = (2*f (‖y‖^2)) • innerSL ℝ y := by
  have h := ((int_deriv hf (‖y‖^2)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_ofNat,mul_comm] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y a : E) :
    fderiv ℝ (fderiv ℝ (test f)) y a a =
      2*f (‖y‖^2)*‖a‖^2 + 4*deriv (f) (‖y‖^2) * ⟪a,y⟫^2 := by
  have hg := hf.differentiable (by simp)
  have hq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hd := (((hg _).hasDerivAt.comp_hasFDerivAt y hq).const_mul 2).smul
    (innerSL ℝ (E := E)).hasFDerivAt
  have he : fderiv ℝ (test (E := E) f) =
      (fun z : E => 2*(f ∘ (fun w => ‖w‖^2)) z) • (innerSL ℝ (E := E)) :=
    funext (test_first hf)
  rw [he,hd.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, Function.comp_apply]
  change 2*f (‖y‖^2)*⟪a,a⟫ +
    2*(deriv (f) (‖y‖^2)*(2*⟪y,a⟫))*⟪y,a⟫ = _
  rw [real_inner_self_eq_norm_sq,real_inner_comm y]
  ring


omit [MeasurableSpace E] [BorelSpace E] in
theorem Profile.laplacian (hf : Profile f) (y : E) :
    (Δ (test (E := E) f)) y = 2*(Module.finrank ℝ E:ℝ)*f (‖y‖^2) +
      4*deriv f (‖y‖^2)*‖y‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change ∑ i, iteratedFDeriv ℝ 2 (test f) y ![b i,b i] = _
  simp [iteratedFDeriv_two_apply, test_second hf.smooth, b.norm_eq_one]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,b.sum_sq_inner_right]
  ring

def scaled (f : ℝ → ℝ) (x : E) (s : ℝ) (y : E) := test f (s⁻¹ • (y-x))

def weight (f : ℝ → ℝ) (x : E) (s : ℝ) (y : E) :=
  - f (‖y-x‖^2 / s^2) / s^Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_eq (f : ℝ → ℝ) (x y : E) (s : ℝ) :
    scaled f x s y = intProfile f (‖y-x‖^2 / s^2) := by
  unfold scaled test
  rw [norm_smul, mul_pow,Real.norm_eq_abs,sq_abs,inv_pow]
  congr 1
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem Profile.scaled_laplacian (hf : Profile f) (x y : E) (s : ℝ) :
    (Δ (scaled f x s)) y = (s⁻¹)^2 *
      (2*(Module.finrank ℝ E:ℝ)*f (‖y-x‖^2 / s^2) +
        4*deriv f (‖y-x‖^2 / s^2)*(‖y-x‖^2 / s^2)) := by
  have h := Poisson.affine_laplacian hf.test_smooth s⁻¹ (-(s⁻¹ • x)) y
  simp_rw [← sub_eq_add_neg,← smul_sub] at h
  rw [hf.laplacian, norm_smul, mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    show (s^2)⁻¹*‖y-x‖^2 = ‖y-x‖^2/s^2 by ring] at h
  rw [inv_pow]
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
theorem Profile.weight_deriv (hf : Profile f) (x y : E) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => weight f x r y)
      (s/(2*s^Module.finrank ℝ E) * (Δ (scaled f x s)) y) s := by
  let d := Module.finrank ℝ E
  have hq := (hasDerivAt_const s (‖y-x‖^2)).div (hasDerivAt_pow 2 s) (by positivity)
  have hg := hf.smooth.differentiable (by simp)
  have h := (((hg _).hasDerivAt.comp s hq).neg).div (hasDerivAt_pow d s) (by positivity)
  rw [hf.scaled_laplacian]
  convert! h using 1
  simp only [Pi.neg_apply, Function.comp_apply, Pi.div_apply, Nat.cast_ofNat, zero_mul, zero_sub,
    Nat.reduceSub, pow_one]
  have hpow : s*((d:ℝ)*s^(d-1)) = (d:ℝ)*s^d := by
    cases d with
    | zero => simp
    | succ d => rw [Nat.succ_sub_one,pow_succ]; ring
  have he : (d:ℝ)*s^(d-1) = (d:ℝ)*s^d/s :=
    (eq_div_iff hs.ne').mpr (by rw [mul_comm]; exact hpow)
  rw [he]
  unfold d
  field_simp
  ring

end InteriorCMA.Density
