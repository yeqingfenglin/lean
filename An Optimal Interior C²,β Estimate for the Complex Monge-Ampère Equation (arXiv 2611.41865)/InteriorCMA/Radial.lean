import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A compact radial potential for a dyadic difference of smooth averages

In real dimension 2n the Laplacian of P is 2^(2n)ρ(2·) − ρ. The
nonnegative smooth density ρ has positive total mass. This gives a
direct compact test for the distributional limit in Section 4.2.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Poisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gate (q : ℝ) := Real.smoothTransition (4*q-1)

theorem gate_smooth : ContDiff ℝ ∞ gate :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ => 4*q-1))

theorem gate_mono : Monotone gate :=
  fun x y h => Real.smoothTransition.monotone (by linarith)

theorem gate_zero {q : ℝ} (h : q ≤ 1/4) : gate q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem gate_one {q : ℝ} (h : 1/2 ≤ q) : gate q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem dgate_zero {q : ℝ} (h : q < 1/4) : deriv gate q = 0 := by
  have he : gate =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with z hz
    exact gate_zero hz.le
  rw [he.deriv_eq]
  simp

theorem dgate_one {q : ℝ} (h : 1/2 < q) : deriv gate q = 0 := by
  have he : gate =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h] with z hz
    exact gate_one hz.le
  rw [he.deriv_eq]
  simp

def flux (n : ℕ) (q : ℝ) := (gate (4*q) - gate q) / q^n

def density (n : ℕ) (q : ℝ) := 4 * deriv gate q * q / q^n

theorem flux_smooth (n : ℕ) : ContDiff ℝ ∞ (flux n) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst q
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)] with z hz
    simp [flux, gate_zero (show 4*z ≤ 1/4 by linarith), gate_zero (show z ≤ 1/4 by linarith)]
  have hs := gate_smooth
  unfold flux
  fun_prop (disch := positivity)

theorem density_smooth (n : ℕ) : ContDiff ℝ ∞ (density n) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst q
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with z hz
    simp [density,dgate_zero hz]
  have hs := (contDiff_infty_iff_deriv.mp gate_smooth).2
  unfold density
  fun_prop (disch := positivity)

def primitive (n : ℕ) (q : ℝ) := ∫ r in (1:ℝ)..q, flux n r

theorem primitive_hasDeriv (n : ℕ) (q : ℝ) :
    HasDerivAt (primitive n) (flux n q) q := by
  have hs := (flux_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
    hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt

theorem primitive_smooth (n : ℕ) : ContDiff ℝ ∞ (primitive n) := by
  rw [contDiff_infty_iff_deriv, show deriv (primitive n) = flux n from
    funext fun q => (primitive_hasDeriv n q).deriv]
  exact ⟨fun q => (primitive_hasDeriv n q).differentiableAt,flux_smooth n⟩

def rho (n : ℕ) (y : E) := density n (‖y‖^2)

def kernel (n : ℕ) (y : E) := primitive n (‖y‖^2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_smooth (n : ℕ) : ContDiff ℝ ∞ (kernel (E := E) n) :=
  (primitive_smooth n).comp (contDiff_id.norm_sq ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_smooth (n : ℕ) : ContDiff ℝ ∞ (rho (E := E) n) :=
  (density_smooth n).comp (contDiff_id.norm_sq ℝ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_zero (n : ℕ) {y : E} (hy : 1/2 ≤ ‖y‖^2) : kernel n y = 0 := by
  unfold kernel primitive
  have he : (∫ _ : ℝ in (1:ℝ)..‖y‖^2, (0:ℝ)) = 0 := by simp
  rw [← he]
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : 1/2 ≤ z := by
    rcases mem_uIcc.mp hz with h|h <;> linarith [h.1]
  simp [flux,gate_one hz',gate_one (show 1/2 ≤ 4*z by linarith)]


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_zero (n : ℕ) {y : E} (hy : 1/2 < ‖y‖^2) : rho n y = 0 := by
  simp [rho,density,dgate_one hy]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rho_nonneg (n : ℕ) (y : E) : 0 ≤ rho n y :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) gate_mono.deriv_nonneg)
    (sq_nonneg _)) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
theorem rho_compact (n : ℕ) : HasCompactSupport (rho (E := E) n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro y hy
  by_contra h
  have hz : 1 < ‖y‖ := by simpa [mem_closedBall] using h
  exact hy (rho_zero n (by nlinarith))

omit [MeasurableSpace E] [BorelSpace E] in
theorem kernel_compact (n : ℕ) : HasCompactSupport (kernel (E := E) n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro y hy
  by_contra h
  have hz : 1 < ‖y‖ := by simpa [mem_closedBall] using h
  exact hy (kernel_zero n (by nlinarith))

theorem mass_pos [Nontrivial E] (n : ℕ) : 0 < ∫ y : E, rho n y := by
  obtain ⟨q,hq,hd⟩ := exists_deriv_eq_slope gate (by norm_num : (1:ℝ)/4 < 1/2)
    gate_smooth.continuous.continuousOn (gate_smooth.differentiable (by simp)).differentiableOn
  rw [gate_one le_rfl,gate_zero le_rfl] at hd
  have hq' : 0 < q := by linarith [hq.1]
  obtain ⟨y,hy⟩ := exists_norm_eq E (Real.sqrt_nonneg q)
  have hpos : 0 < rho n y := by
    unfold rho
    rw [hy, Real.sq_sqrt hq'.le]
    unfold density
    rw [hd]
    exact div_pos (mul_pos (by norm_num) hq') (by positivity)
  have hc := (rho_smooth (E := E) n).continuous
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (rho_compact n)) (rho_nonneg n) hpos.ne'

theorem flux_equation (n : ℕ) (q : ℝ) :
    (n:ℝ) * flux n q + q * deriv (flux n) q =
      (2^(2*n) * density n (4*q) - density n q) / 4 := by
  by_cases hq : q = 0
  · subst q
    simp [flux,density, gate_zero (by norm_num : (0:ℝ) ≤ 1/4)]
  have hg := gate_smooth.differentiable (by simp)
  have hf := (flux_smooth n).differentiable (by simp)
  have he : (fun t => t^n * flux n t) =ᶠ[𝓝 q] (fun t => gate (4*t) - gate t) := by
    filter_upwards [eventually_ne_nhds hq] with t ht
    unfold flux
    exact mul_div_cancel₀ _ (pow_ne_zero n ht)
  have h1 := ((hasDerivAt_pow n q).mul (hf q).hasDerivAt).deriv
  have hd : HasDerivAt (fun t : ℝ => 4*t) 4 q := by
    simpa using (hasDerivAt_id' q).const_mul (4:ℝ)
  have h2 := (((hg (4*q)).hasDerivAt.comp q hd).sub (hg q).hasDerivAt).deriv
  have h := (h1.symm.trans he.deriv_eq).trans h2
  have hp : q*((n:ℝ)*q^(n-1)) = (n:ℝ)*q^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  unfold density
  rw [mul_pow, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  field_simp
  rw [mul_comm q (4:ℝ)]
  linarith [congrArg (fun a : ℝ => q*a) h, congrArg (fun a => a * flux n q) hp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_first (n : ℕ) (y : E) :
    fderiv ℝ (kernel n) y = (2*flux n (‖y‖^2)) • innerSL ℝ y := by
  have h := ((primitive_hasDeriv n (‖y‖^2)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_ofNat,mul_comm] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_second (n : ℕ) (y a : E) :
    fderiv ℝ (fderiv ℝ (kernel n)) y a a =
      2*flux n (‖y‖^2)*‖a‖^2 + 4*deriv (flux n) (‖y‖^2) * ⟪a,y⟫^2 := by
  have hg := (flux_smooth n).differentiable (by simp)
  have hq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hf := (((hg _).hasDerivAt.comp_hasFDerivAt y hq).const_mul 2).smul
    (innerSL ℝ (E := E)).hasFDerivAt
  have he : fderiv ℝ (kernel (E := E) n) =
      (fun z : E => 2*(flux n ∘ (fun w => ‖w‖^2)) z) • (innerSL ℝ (E := E)) :=
    funext (kernel_first n)
  rw [he,hf.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, Function.comp_apply]
  change 2*flux n (‖y‖^2)*⟪a,a⟫ +
    2*(deriv (flux n) (‖y‖^2)*(2*⟪y,a⟫))*⟪y,a⟫ = _
  rw [real_inner_self_eq_norm_sq,real_inner_comm y]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem kernel_laplacian (n : ℕ) (hd : Module.finrank ℝ E = 2*n) (y : E) :
    (Δ (kernel (E := E) n)) y = 2^(2*n) * rho n ((2:ℝ) • y) - rho n y := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change ∑ i, iteratedFDeriv ℝ 2 (kernel n) y ![b i,b i] = _
  simp [iteratedFDeriv_two_apply, kernel_second, b.norm_eq_one]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,b.sum_sq_inner_right,hd]
  unfold rho
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_pow,
    show (2:ℝ)^2 = 4 by norm_num, Nat.cast_mul,Nat.cast_ofNat]
  linarith [flux_equation n (‖y‖^2)]

end InteriorCMA.Poisson
