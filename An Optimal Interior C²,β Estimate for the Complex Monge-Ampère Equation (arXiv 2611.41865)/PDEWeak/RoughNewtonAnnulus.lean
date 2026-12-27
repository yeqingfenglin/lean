import PDEWeak.RoughNewtonFundamental

/-!
# Annular cancellation for the unit-mass fundamental solution

Away from the origin the Hessian of the fundamental solution is the
Newton kernel multiplied by the inverse surface area. The cancellation
on every centred annulus is unchanged. The estimate in Section 4 then
uses the weak Harnack inequality on the same ball and at the same scale.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open MeasureTheory Metric Set Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {a b x y : ComplexModel n} {v : ComplexModel n → ℝ}
  {H M r s : ℝ}
local notation "X" => ComplexModel n

/-- The dimensional size bound for a pair of real unit directions. -/
def fundamentalSize (n : ℕ) : ℝ :=
  (2 / (∫ z : ComplexModel n, rho n z)) * ((Module.finrank ℝ (ComplexModel n) : ℝ) + 1)

theorem fundamental_hessian (hn : 2 ≤ n) (hy : y ≠ 0) (a b : X) :
    fderiv ℝ (fderiv ℝ fundamental) y a b =
      (2 / (∫ z : X, rho n z)) * newton a b y := by
  have he : (fundamental : X → ℝ) = (2 / (∫ z : X, rho n z)) • potential := by
    funext z
    rw [fundamental, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  have hd : 2 < Module.finrank ℝ X := by rw [dim]; omega
  rw [he, second_const, ← potential_hessian hd hy a b]
  rfl

/-- Pointwise size with exponent equal to the real dimension. -/
theorem fundamental_size (hn : 2 ≤ n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hy : y ≠ 0) :
    |fderiv ℝ (fderiv ℝ fundamental) y a b| ≤ fundamentalSize n / ‖y‖^(2*n) := by
  let _ : NeZero n := ⟨by omega⟩
  have hc : 0 < 2 / (∫ z : X, rho n z) := div_pos (by norm_num) (mass_pos n)
  have h := newton_size a b hy
  rw [ha, hb, mul_one, mul_one, dim] at h
  rw [fundamental_hessian hn hy, abs_mul, abs_of_pos hc, fundamentalSize, dim, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h hc.le

/-- Zero integral on every centred annulus, with arbitrary outer radius. -/
theorem fundamental_band_cancel (hn : 2 ≤ n) (a b : X) (hr : 0 < r) (s : ℝ) :
    (∫ y in band r s, fderiv ℝ (fderiv ℝ fundamental) y a b) = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  calc
    _ = ∫ y in band r s, (2 / (∫ z : X, rho n z)) * newton a b y := by
      apply setIntegral_congr_fun (measurable_band _ _)
      intro y hy
      have hy' : y ≠ 0 := fun he => hy.2 (he.symm ▸ mem_ball_self hr)
      exact fundamental_hessian hn hy' a b
    _ = 0 := by rw [integral_const_mul, newton_band_cancel a b hr s, mul_zero]

theorem fundamental_cancel (hn : 2 ≤ n) (a b : X) (hs : 0 < s) :
    (∫ y in shell s, fderiv ℝ (fderiv ℝ fundamental) y a b) = 0 := by
  rw [← fundamental_band_cancel hn a b (half_pos hs) s]
  exact setIntegral_congr_set (shell_ae_band hs)

/-- The actual Hessian entry satisfies the annular kernel hypotheses.
Its value at the pole plays no role. -/
theorem fundamental_kernel (hn : 2 ≤ n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Kernel (fun y => fderiv ℝ (fderiv ℝ fundamental) y a b) (fundamentalSize n) := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_, ?_, fun _ hs => fundamental_cancel hn a b hs⟩
  · apply measurable_of_measurable_on_compl_singleton (0:X)
    have he : {y : X | y ≠ 0}.domRestrict (fun y => fderiv ℝ (fderiv ℝ fundamental) y a b) =
        fun y => (2 / (∫ z : X, rho n z)) * newton a b y.val :=
      funext fun y => fundamental_hessian hn y.property a b
    rw [he]
    exact measurable_const.mul ((measurable_newton a b).comp measurable_subtype_coe)
  · have hm := mass_pos (E := X) n
    unfold fundamentalSize
    positivity
  · intro y hy
    rw [dim]
    exact fundamental_size hn ha hb hy

/-- The displayed annular kernel estimate (4.18), for any two real unit
directions. The constant is independent of the point and the radius. -/
theorem annularKernelEstimate (hn : 2 ≤ n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : Continuous v) (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hh : WeakHarnack v x H) (hs : 0 < s) (hs' : s ≤ 1/8) :
    |∫ y in shell s, fderiv ℝ (fderiv ℝ fundamental) y a b * v (x-y)| ≤
      factor X (fundamentalSize n) H * (upper v x (2*s) - upper v x (s/2) + s^2) :=
  annular_estimate (fundamental_kernel hn ha hb) hc.measurable hv hh hs hs'

/-- Uniform absolute summation over all dyadic annuli. -/
theorem fundamental_dyadic (hn : 2 ≤ n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : Continuous v) (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hH : 0 ≤ H) (hh : WeakHarnack v x H) :
    let F := term (fun y => fderiv ℝ (fderiv ℝ fundamental) y a b) v x
    let C := factor X (fundamentalSize n) H * (2*M+1/48)
    (∀ N : ℕ, ∑ j ∈ Finset.range N, |F j| ≤ C) ∧
      Summable (fun j => |F j|) ∧ (∑' j, |F j|) ≤ C := by
  have hk := fundamental_kernel hn ha hb
  have h := dyadic_absolute hk hc.measurable hv hH hh
  have hsum := dyadic_summable hk hc.measurable hv hH hh
  exact ⟨h, hsum, hsum.tsum_le_of_sum_range_le h⟩

/-- Uniform bound with an arbitrary, possibly non-dyadic, inner radius. -/
theorem fundamental_cutoffs (hn : 2 ≤ n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : Continuous v) (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hH : 0 ≤ H) (hh : WeakHarnack v x H) (hr : 0 < r) (hr' : r ≤ 1/8) :
    |∫ y in band r (1/8), fderiv ℝ (fderiv ℝ fundamental) y a b * v (x-y)| ≤
      factor X (fundamentalSize n) H * (2*M+1/48) + factor X (fundamentalSize n) M :=
  all_cutoffs (fundamental_kernel hn ha hb) hc.measurable hv hH hh hr hr'

private theorem fundamental_pairing (hn : 2 ≤ n) (a b x : X) (v : X → ℝ)
    {S : Set X} (hs : MeasurableSet S) (h0 : (0:X) ∉ S) :
    (∫ y in S, fderiv ℝ (fderiv ℝ fundamental) y a b * v (x-y)) =
      (2 / (∫ z : X, rho n z)) * ∫ y in S, newton a b y * v (x-y) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun hs
  intro y hy
  have hy' : y ≠ 0 := fun he => h0 (he ▸ hy)
  dsimp only
  rw [fundamental_hessian hn hy', mul_assoc]

/-- Convergence through all positive cutoffs to the sum of the same
annular integrals, without choosing a subsequence. -/
theorem fundamental_principal_value (hn : 2 ≤ n) (a b : X)
    (hc : Continuous v) (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hH : 0 ≤ H) (hh : WeakHarnack v x H) :
    Tendsto (fun r => ∫ y in band r (1/8),
      fderiv ℝ (fderiv ℝ fundamental) y a b * v (x-y)) (𝓝[>] 0)
      (𝓝 (∑' j, term (fun y => fderiv ℝ (fderiv ℝ fundamental) y a b) v x j)) := by
  let _ : NeZero n := ⟨by omega⟩
  have he (j : ℕ) : term (fun y => fderiv ℝ (fderiv ℝ fundamental) y a b) v x j =
      (2 / (∫ z : X, rho n z)) * term (newton a b) v x j :=
    fundamental_pairing hn a b x v (measurable_shell (scale j))
      (fun h => h.2 (mem_closedBall_self (half_pos (scale_bounds j).1).le))
  simp_rw [he]
  rw [tsum_mul_left]
  refine ((principal_value a b hc.measurable hv hH hh hc.continuousAt).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (fundamental_pairing hn a b x v (measurable_band r (1/8))
    (fun h => h.2 (mem_ball_self hr))).symm

end PDEWeak.RoughNewton
