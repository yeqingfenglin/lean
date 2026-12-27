import PDEWeak.RoughNewtonKernelDef

/-!
# Laplacian and inner Hessian estimate for the regularized Newton kernel

The flux identity differentiates the product of the profile slope
with the n-th power of its argument. The inner estimate follows by
scaling the bounded Hessian of the unit profile on the closed unit ball.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
open Metric Set MeasureTheory Filter Laplacian InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {s : ℝ} {y : ComplexModel n}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

private theorem slope_eq (n : ℕ) (q : ℝ) :
    (n:ℝ) * slope n q + q * deriv (slope n) q = density n q / 4 := by
  by_cases hq : q = 0
  · subst q
    simp [slope, density, gate_zero (by norm_num : (0:ℝ) ≤ 1/4)]
  have hf := (slope_smooth n).differentiable (by simp)
  have he : (fun r => r^n * slope n r) =ᶠ[𝓝 q] gate := by
    filter_upwards [eventually_ne_nhds hq] with r hr
    exact mul_div_cancel₀ _ (pow_ne_zero n hr)
  have h := (((hasDerivAt_pow n q).mul (hf q).hasDerivAt).deriv.symm.trans he.deriv_eq)
  have hp : q*((n:ℝ)*q^(n-1)) = (n:ℝ)*q^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  unfold density
  field_simp
  linarith only [congrArg (fun c : ℝ => q*c) h, congrArg (fun c => c * slope n q) hp]

private theorem profile_first (y : X) :
    fderiv ℝ profile y = (2*slope n (‖y‖^2)) • innerSL ℝ y := by
  have h := ((P_hasDeriv n (‖y‖^2)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, mul_comm] at h
  exact h

private theorem profile_second (y a : X) :
    fderiv ℝ (fderiv ℝ profile) y a a =
      2*slope n (‖y‖^2)*‖a‖^2 + 4*deriv (slope n) (‖y‖^2) * ⟪a,y⟫^2 := by
  have hg := (slope_smooth n).differentiable (by simp)
  have hq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hf := (((hg _).hasDerivAt.comp_hasFDerivAt y hq).const_mul 2).smul
    (innerSL ℝ (E := X)).hasFDerivAt
  have he : fderiv ℝ (profile : X → ℝ) =
      (fun z : X => 2*(slope n ∘ (fun w => ‖w‖^2)) z) • (innerSL ℝ (E := X)) :=
    funext profile_first
  rw [he, hf.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, Function.comp_apply]
  change 2*slope n (‖y‖^2)*⟪a,a⟫ +
    2*(deriv (slope n) (‖y‖^2)*(2*⟪y,a⟫))*⟪y,a⟫ = _
  rw [real_inner_self_eq_norm_sq, real_inner_comm y]
  ring

theorem profile_lap (y : X) : Δ profile y = rho n y := by
  let b := stdOrthonormalBasis ℝ X
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change ∑ i, iteratedFDeriv ℝ 2 profile y ![b i,b i] = _
  simp [iteratedFDeriv_two_apply, profile_second, b.norm_eq_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, b.sum_sq_inner_right, dim, Nat.cast_mul, Nat.cast_ofNat]
  unfold rho
  linarith only [slope_eq n (‖y‖^2)]

theorem regular_lap (_hn : 2 ≤ n) (hs : 0 < s) (y : X) :
    Δ (regular s) y = shrink (rho n) s y / s^d := by
  have hf : ContDiff ℝ ∞ (shrink (profile : X → ℝ) s) :=
    (profile_smooth n).comp (by fun_prop : ContDiff ℝ ∞ (fun y : X => s⁻¹ • y))
  have h := affine_laplacian (profile_smooth n) s⁻¹ 0 y
  simp only [add_zero, profile_lap] at h
  change Δ ((s^2/s^d) • shrink profile s) y = _
  rw [laplacian_smul _ (contDiff_infty.mp hf 2).contDiffAt]
  unfold shrink
  rw [h, smul_eq_mul]
  field_simp

theorem second_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  rw [fderiv_const_smul_field]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) c) x

theorem regular_second (hs : 0 < s) (y : X) :
    fderiv ℝ (fderiv ℝ (regular s)) y =
      (s^d)⁻¹ • fderiv ℝ (fderiv ℝ profile) (s⁻¹ • y) := by
  change fderiv ℝ (fderiv ℝ ((s^2/s^d) • shrink profile s)) y = _
  rw [second_const]
  ext a b
  have h := affine_hessian (profile_smooth n) s⁻¹ 0 y a b
  simp only [add_zero] at h
  unfold shrink
  simp only [smul_apply, smul_eq_mul, h]
  field_simp

theorem regular_bound (_hn : 2 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ y ∈ ball (0:X) s,
      ‖fderiv ℝ (fderiv ℝ (regular s)) y‖ ≤ A/s^d := by
  have hc := (contDiff_infty_iff_fderiv.mp
    (contDiff_infty_iff_fderiv.mp (profile_smooth n)).2).2.continuous
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A,(norm_nonneg _).trans (hA _ (mem_closedBall_self zero_le_one)),?_⟩
  intro s hs y hy
  have hi : s⁻¹ • y ∈ closedBall (0:X) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hs, mul_one]
    simpa [dist_zero_right] using (mem_ball.mp hy).le
  rw [regular_second hs]
  refine le_trans (le_of_eq (scalar_norm (s^d)⁻¹
    (fderiv ℝ (fderiv ℝ profile) (s⁻¹ • y)))) ?_
  rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hA _ hi) (by positivity)

end PDEWeak.RoughNewton
