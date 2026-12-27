import PDEWeak.RoughNewtonRemainder
import PDEWeak.RoughPoissonEntry

/-!
# The Newton fundamental solution in real dimension 2n

The radial regularizations have Laplacians with the same positive mass.
After division by that mass, integration against the Laplacian of any
smooth compactly supported test is evaluation at the pole. This also
identifies the harmonic part of the normalized local representation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {o : ComplexModel n} {φ u w : ComplexModel n → ℝ} {B s : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

/-- The Newton kernel for the real Laplacian, with unit mass at the pole. -/
def fundamental (x : X) : ℝ := (2 * potential x) / (∫ y : X, rho n y)

private theorem power_local (hn : 2 ≤ n) :
    LocallyIntegrable (fun y : X => ‖y‖ ^ (2 - (d : ℝ))) volume := by
  apply locallyIntegrable_of_norm_le_rpow (by rw [dim]; omega)
    (C := 1) (α := (d : ℝ) - 2) (by linarith)
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul, neg_sub]
  · apply Measurable.aestronglyMeasurable
    fun_prop

theorem fundamental_locallyIntegrable (hn : 2 ≤ n) :
    LocallyIntegrable (fundamental : X → ℝ) volume := by
  let c := (2 * (2 - (d : ℝ))⁻¹) / (∫ y : X, rho n y)
  have he : (fundamental : X → ℝ) = c • (fun y : X => ‖y‖ ^ (2 - (d : ℝ))) := by
    funext y
    rw [fundamental, potential, Pi.smul_apply, smul_eq_mul]
    unfold c
    ring
  rw [he]
  exact (power_local hn).smul c

private theorem regular_pair (hn : 2 ≤ n) (hs : 0 < s)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ y, regular s y * Δ φ y) = approx n s φ 0 := by
  obtain ⟨R,hR,hr⟩ := hc.isCompact.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : X) := ⟨R,R+1,hR,by linarith⟩
  let v (y : X) := χ y * regular s y
  have hv : ContDiff ℝ ∞ v := χ.contDiff.mul (regular_smooth hn hs)
  have hv' : HasCompactSupport v := χ.hasCompactSupport.mul_right
  have he (y : X) (hy : y ∈ tsupport φ) : v =ᶠ[𝓝 y] regular s := by
    have hy' : y ∈ ball (0 : X) χ.rIn := mem_ball_zero_iff.mpr (hr y hy)
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hy'] with z hz
    change χ z = 1 at hz
    unfold v
    rw [hz, one_mul]
  have ht := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume)
    (hv'.toSchwartzMap hv) (hc.toSchwartzMap hφ)
  simp only [SchwartzMap.laplacian_apply] at ht
  change (∫ y, v y * Δ φ y) = ∫ y, Δ v y * φ y at ht
  rw [← average_conv]
  refine Eq.trans (integral_congr_ae ?_) (ht.trans (integral_congr_ae ?_))
  · filter_upwards with y
    by_cases hy : y ∈ tsupport φ
    · rw [(he y hy).eq_of_nhds]
    rw [image_eq_zero_of_notMem_tsupport (mt (fun h => RoughPoisson.support_lap φ h) hy),
      mul_zero, mul_zero]
  · filter_upwards with y
    by_cases hy : y ∈ tsupport φ
    · rw [(laplacian_congr_nhds (he y hy)).eq_of_nhds, regular_lap hn hs]
      simp only [smul_eq_mul, averageKernel, shrink, zero_sub, smul_neg, rho, norm_neg, mul_comm]
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem regular_test_limit (hn : 2 ≤ n) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ y, regular (scale j) y * φ y) atTop
      (𝓝 (∫ y, 2 * potential y * φ y)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,h⟩ := regular_values (n := n)
  let C := max A |2 * (2 - (d : ℝ))⁻¹|
  have hi : Integrable (fun y => C * ‖y‖ ^ (2 - (d : ℝ)) * |φ y|) volume :=
    ((power_local hn).smul C).integrable_smul_right_of_hasCompactSupport hφ.abs hc.abs
  apply tendsto_integral_of_dominated_convergence _ _ hi
  · intro j
    have hs := (scale_bounds j).1
    filter_upwards [volume.ae_ne (0:X)] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases le_or_gt (scale j) ‖y‖ with h₁ | h₁
    · rw [regular_eq hn hs h₁, potential, ← mul_assoc, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hd : (2 : ℝ) < d := by rw [dim]; norm_cast; omega
    have hp := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) h₁.le (sub_nonpos.mpr hd.le)
    rw [Real.rpow_sub_natCast hs.ne', Real.rpow_two] at hp
    exact (h _ hs y (mem_ball_zero_iff.mpr h₁)).trans
      (mul_le_mul (le_max_left _ _) hp (by positivity) (hA.trans (le_max_left _ _)))
  · have hs : Tendsto scale atTop (𝓝 0) := by
      unfold scale
      simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
        (by norm_num) (by norm_num)).div_const (8:ℝ)
    filter_upwards [volume.ae_ne (0:X)] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.eventually (gt_mem_nhds (norm_pos_iff.mpr hy))] with j hj
    rw [regular_eq hn (scale_bounds j).1 hj.le]
  · intro j
    exact ((regular_smooth hn (scale_bounds j).1).continuous.mul hφ).aestronglyMeasurable

/-- The normalized kernel has distributional Laplacian equal to the
Dirac mass at the origin, for tests with arbitrary compact support. -/
theorem fundamental_solution (hn : 2 ≤ n) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ y, fundamental y * Δ φ y) = φ 0 := by
  let _ : NeZero n := ⟨by omega⟩
  have hΔ : HasCompactSupport (Δ φ) :=
    hc.of_isClosed_subset isClosed_closure (RoughPoisson.support_lap φ)
  have ht := regular_test_limit hn (RoughPoisson.smooth_lap hφ).continuous hΔ
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  have hM' := (norm_nonneg _).trans (hM _ (mem_closedBall_self (by norm_num)))
  have hlim := tendsto_approx n hφ.continuous hM' (fun y hy =>
    (Real.norm_eq_abs _).symm.trans_le (hM y (ball_subset_closedBall hy))) (mem_ball_self one_pos)
  have he := tendsto_nhds_unique (ht.congr fun j =>
    regular_pair hn (scale_bounds j).1 hφ hc) hlim
  simp only [fundamental, div_mul_eq_mul_div, integral_div, he,
    mul_div_cancel_right₀ _ (mass_pos (E := X) n).ne']

/-- Evaluation against a translated fundamental solution. -/
theorem fundamental_solution_at (hn : 2 ≤ n) (x : X) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ y, fundamental (x-y) * Δ φ y) = φ x := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  have hψ : ContDiff ℝ ∞ (fun y : X => φ (x-y)) :=
    hφ.comp (contDiff_const.sub contDiff_id)
  have ht := fundamental_solution hn hψ (hc.comp_homeomorph (Homeomorph.subLeft x))
  rw [← integral_sub_left_eq_self _ volume x]
  simpa only [flip_lap hφ, sub_sub_cancel, sub_zero] using ht

/-- The remainder after subtracting the convolution with the unit-mass
fundamental solution agrees with the smooth harmonic representative. -/
theorem Represents.fundamental_remainder (h : Represents o u w)
    (hn : 2 ≤ n) (hu : Continuous u) (hB : 0 ≤ B)
    (hw : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B) :
    EqOn (u - conv fundamental (mask o w))
      ((∫ y : X, rho n y)⁻¹ • remainder o u w) (ball o (5/4)) := by
  let _ : NeZero n := ⟨by omega⟩
  intro x hx
  let m := ∫ y : X, rho n y
  have hm : 0 < m := mass_pos n
  have he : conv fundamental (mask o w) x = newtonPotential o w x / m := by
    simp only [conv, fundamental, newtonPotential, smul_eq_mul, ← mul_div_assoc, integral_div, m]
  rw [Pi.sub_apply, he, Pi.smul_apply, smul_eq_mul]
  change u x - newtonPotential o w x / m = m⁻¹ * remainder o u w x
  rw [← div_eq_inv_mul, sub_eq_iff_eq_add', ← add_div, h.split hn hu hB hw hb hx]
  exact (mul_div_cancel_right₀ _ hm.ne').symm

theorem Represents.fundamental_harmonic (h : Represents o u w)
    (hn : 2 ≤ n) (hu : Continuous u) (hB : 0 ≤ B)
    (hw : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    {x : X} (hx : x ∈ ball o (5/4)) :
    Δ (u - conv fundamental (mask o w)) x = 0 := by
  have he := (h.fundamental_remainder hn hu hB hw hb).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds hx)
  rw [(laplacian_congr_nhds he).eq_of_nhds,
    laplacian_smul _ (contDiff_infty.mp (remainder_smooth hn hu hw) 2).contDiffAt,
    h.remainder_harmonic hn hu hw hx, smul_zero]

end PDEWeak.RoughNewton
