import InteriorCMA.Blocks
import InteriorCMA.Annuli
import InteriorCMA.Distribution

/-!
# Identifying the sum of the compact potentials

After the Green parameter tends to zero, every dyadic block is the
difference of consecutive smooth averages. The innermost average tends
to the original function times the mass of ρ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA.Poisson
open InteriorCMA.Annuli
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {n : ℕ} {u : E → ℝ} {x o : E} {s U : ℝ}

/-- A scaled average whose mass is independent of the radius. -/
def approx (n : ℕ) (s : ℝ) (u : E → ℝ) (x : E) :=
  conv (shrink (rho n) s) u x / s^Module.finrank ℝ E

theorem approx_repr (n : ℕ) (hs : 0 < s) (u : E → ℝ) (x : E) :
    approx n s u x = ∫ y, u (x-s • y) * rho n y := by
  let _ : Measure.IsNegInvariant (volume : Measure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => u (x-s • y) * rho n y) hs.le
  simp only [smul_inv_smul₀ hs.ne',smul_eq_mul] at h
  unfold approx conv shrink
  rw [div_eq_iff (pow_ne_zero _ hs.ne'), mul_comm _ (s^Module.finrank ℝ E),← h]
  rw [← integral_sub_left_eq_self (fun y => u (x-y) * rho n (s⁻¹ • y)) volume x]
  simp only [sub_sub_cancel,smul_eq_mul]

theorem tendsto_approx (n : ℕ) (hu : Continuous u) (_hU : 0 ≤ U)
    (hb : ∀ y ∈ ball o 2, |u y| ≤ U) (hx : x ∈ ball o 1) :
    Tendsto (fun j => approx n (scale j) u x) atTop
      (𝓝 (u x * ∫ y : E, rho n y)) := by
  have hs : Tendsto scale atTop (𝓝 0) := by
    unfold scale
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).div_const (8:ℝ)
  have hr := (rho_smooth (E := E) n).continuous
  have hi := hr.integrable_of_hasCompactSupport (μ := volume) (rho_compact n)
  simp_rw [fun j => approx_repr n (scale_bounds j).1 u x]
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => U * |rho n y|) _ _
    (hi.abs.const_mul U)
  · filter_upwards with y
    have ht := hu.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x)).sub (hs.smul (tendsto_const_nhds (x := y))))
    simpa using ht.mul_const (rho n y)
  · exact Eventually.of_forall fun j =>
      ((hu.comp (by fun_prop : Continuous (fun y : E => x-scale j • y))).mul hr).aestronglyMeasurable
  · filter_upwards with j
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : rho n y = 0
    · simp [hy]
    have hyy : ‖y‖ ≤ 1 := by
      by_contra! h
      exact hy (rho_zero _ (by nlinarith))
    have hmem : x-scale j • y ∈ ball o 2 := by
      have hdist : dist (x-scale j • y) x ≤ 1/8 := by
        rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
          norm_smul, Real.norm_of_nonneg (scale_bounds j).1.le]
        exact (mul_le_of_le_one_right (scale_bounds j).1.le hyy).trans (scale_bounds j).2
      apply mem_ball.mpr
      linarith [mem_ball.mp hx,dist_triangle (x-scale j • y) x o]
    exact mul_le_mul_of_nonneg_right (hb _ hmem) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem shifted_laplacian (hd : Module.finrank ℝ E = 2*n) (x y : E) (s : ℝ) :
    (Δ fun z => shrink (kernel n) s (x-z)) y = (s⁻¹)^2 *
      (2^(2*n) * shrink (rho n) (s/2) (x-y) - shrink (rho n) s (x-y)) := by
  have he (z : E) : -s⁻¹ • z + s⁻¹ • x = s⁻¹ • (x-z) := by
    rw [neg_smul, add_comm, smul_sub,sub_eq_add_neg]
  have h := affine_laplacian (kernel_smooth n) (-s⁻¹) (s⁻¹ • x) y
  simp_rw [he,neg_sq,kernel_laplacian n hd] at h
  rw [smul_smul,show 2*s⁻¹ = (s/2)⁻¹ by ring] at h
  exact h

theorem integral_shifted (hd : Module.finrank ℝ E = 2*n)
    (hu : Continuous u) (hs : 0 < s) (x : E) :
    (s^2/s^Module.finrank ℝ E) * (∫ y, u y * (Δ fun z => shrink (kernel n) s (x-z)) y) =
      approx n (s/2) u x - approx n s u x := by
  have hi (r : ℝ) (hr : 0 < r) :
      Integrable (fun y => u y * shrink (rho n) r (x-y)) volume := by
    have hp := rho_bump (E := E) n
    exact (hp.shrink_compact hr).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hu.locallyIntegrable (hp.shrink_smooth r).continuous x
  have he (y : E) : u y * (Δ fun z => shrink (kernel n) s (x-z)) y =
      (s⁻¹)^2*(2^(2*n)*(u y * shrink (rho n) (s/2) (x-y)) - u y * shrink (rho n) s (x-y)) := by
    rw [shifted_laplacian hd]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub ((hi _ (half_pos hs)).const_mul _) (hi _ hs),
    integral_const_mul]
  unfold approx conv
  simp only [smul_eq_mul,hd,div_pow]
  field_simp

theorem block_limit {u : ComplexModel n → ℝ} (hu : Continuous u)
    (hs : 0 < s) (hs1 : s ≤ 1/8) (x : ComplexModel n) :
    Tendsto (fun t => piece (kernel n) s (normalized u t) x) (𝓝[>] 0)
      (𝓝 ((approx n (s/2) u x - approx n s u x) / (8*((n:ℝ)+1)))) := by
  have hd : Module.finrank ℝ (ComplexModel n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  let p := shrink (kernel (E := ComplexModel n) n) s
  let f (y : ComplexModel n) := p (x-y)
  have hp : ContDiff ℝ ∞ p := (kernel_bump n).shrink_smooth s
  have hf : ContDiff ℝ 2 f := (contDiff_infty.mp hp 2).comp (by fun_prop : ContDiff ℝ 2
    (fun y : ComplexModel n => x-y))
  have hsub : Function.support f ⊆ ball x 1 := by
    intro y hy
    have hz := (kernel_bump (E := ComplexModel n) n).shrink_support hs
      (subset_tsupport p (show x-y ∈ Function.support p from hy))
    have hh : dist y x < s := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hz
    exact mem_ball.mpr (by linarith)
  rw [← integral_shifted hd hu hs x,mul_div_assoc]
  have h := (green_quotient_distribution hu hf hsub).const_mul
    (s^2/s^Module.finrank ℝ (ComplexModel n))
  apply h.congr'
  filter_upwards with t
  unfold piece conv normalized
  simp only [f,p,smul_eq_mul,mul_comm]

theorem blocks_limit {u : ComplexModel n → ℝ} (hu : Continuous u) (x : ComplexModel n)
    (N : ℕ) :
    Tendsto (fun t => ∑ j ∈ Finset.range N, piece (kernel n) (scale j) (normalized u t) x)
      (𝓝[>] 0) (𝓝 ((approx n (scale N) u x - approx n (scale 0) u x) /
        (8*((n:ℝ)+1)))) := by
  have h := tendsto_finsetSum (Finset.range N) (fun j _ =>
    block_limit hu (scale_bounds j).1 (scale_bounds j).2 x)
  simp only [← scale_succ,← Finset.sum_div] at h
  rw [Finset.sum_range_sub (fun j => approx n (scale j) u x) N] at h
  exact h

end InteriorCMA.Poisson
