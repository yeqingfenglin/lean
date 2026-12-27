import PDEWeak.RoughPoissonMeanPair

/-!
# Weak limits for the compact Poisson averages

Continuous test functions can be averaged first. All these averages
have support in a single compact set, so the other factor in the
pairing need only be locally integrable.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Metric Set MeasureTheory Laplacian InteriorCMA.Poisson
open scoped ContDiff Topology Pointwise
noncomputable section
namespace PDEWeak.RoughPoisson.Mean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u φ : E → ℝ} {r : ℝ}

def radius (r : ℝ) (j : ℕ) := r * (1/2:ℝ)^j

theorem radius_bounds (hr : 0 < r) (j : ℕ) : radius r j ∈ Ioc 0 r :=
  ⟨by unfold radius; positivity,mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem radius_succ (r : ℝ) (j : ℕ) : radius r (j+1) = radius r j / 2 := by
  unfold radius
  rw [pow_succ]
  ring

theorem cont_approx (n : ℕ) (hu : LocallyIntegrable u volume) (hr : 0 < r) :
    Continuous (approx n r u) :=
  (cont_conv hu ((rho_bump n).shrink_smooth _).continuous
    ((rho_bump n).shrink_compact hr)).div_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem even_rho (n : ℕ) (r : ℝ) (x : E) :
    shrink (rho n) r (-x) = shrink (rho n) r x := by simp [shrink,rho]

private theorem approx_limit (n : ℕ) (hr : 0 < r) (hφ : Continuous φ)
    (ht : HasCompactSupport φ) (x : E) :
    Tendsto (fun j => approx n (radius r j) φ x) atTop
      (𝓝 (φ x * ∫ y : E, rho n y)) := by
  have hs : Tendsto (radius r) atTop (𝓝 0) := by
    unfold radius
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuous hφ
  have hc := (rho_smooth (E := E) n).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (rho_compact n)
  simp_rw [fun j => approx_repr n (radius_bounds hr j).1 φ x]
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun y => C * ‖rho n y‖) _
    (hi.norm.const_mul C)
  · intro j
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards with y
    have h := hφ.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x)).sub (hs.smul (tendsto_const_nhds (x := y))))
    simpa using h.mul_const (rho n y)
  exact fun j => ((hφ.comp (by fun_prop : Continuous (fun y : E => x-radius r j • y))).mul
    hc).aestronglyMeasurable

private theorem approx_bound (n : ℕ) (φ : E → ℝ) (hφ : Continuous φ)
    (ht : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ x : E, ‖approx n s φ x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuous hφ
  have hc := (rho_smooth (E := E) n).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (rho_compact n)
  refine ⟨∫ y : E, C * ‖rho n y‖,?_⟩
  intro s hs x
  rw [approx_repr n hs]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul C)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

private theorem approx_support (n : ℕ) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (x : E) (hx : x ∉ tsupport φ + closedBall (0:E) r) :
    approx n s φ x = 0 := by
  unfold approx conv
  have hzero (y : E) : φ y • shrink (rho n) s (x-y) = 0 := by
    by_cases hy : φ y = 0
    · simp [hy]
    have he : shrink (rho n) s (x-y) = 0 := by
      by_contra h
      have hb := (rho_bump n).shrink_support hs (subset_tsupport _ h)
      exact hx ⟨y,subset_tsupport φ hy,x-y,
        closedBall_subset_closedBall hsr (ball_subset_closedBall hb),add_sub_cancel _ _⟩
    rw [he,smul_zero]
  simp_rw [hzero]
  simp

theorem pair_limit (n : ℕ) (hr : 0 < r) (hu : LocallyIntegrable u volume)
    (hφ : Continuous φ) (ht : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, u x * approx n (radius r j) φ x) atTop
      (𝓝 ((∫ x, u x * φ x) * ∫ y : E, rho n y)) := by
  let K := tsupport φ + closedBall (0:E) r
  have hK : IsCompact K := IsCompact.add ht (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := approx_bound n φ hφ ht
  have hi := ((hu.integrableOn_isCompact hK).integrable_indicator hK.measurableSet).norm.mul_const C
  rw [← integral_mul_const]
  apply tendsto_integral_of_dominated_convergence _ _ hi
  · intro j
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (hC _ (radius_bounds hr j).1 x) (norm_nonneg _)
    · rw [indicator_of_notMem hx,approx_support n (radius_bounds hr j).1
        (radius_bounds hr j).2 x hx]
      simp
  · filter_upwards with x
    rw [mul_assoc]
    exact (approx_limit n hr hφ ht x).const_mul (u x)
  exact fun j => hu.aestronglyMeasurable.mul
    (cont_approx n hφ.locallyIntegrable (radius_bounds hr j).1).aestronglyMeasurable

theorem approx_pairing (n : ℕ) (hr : 0 < r) (hu : LocallyIntegrable u volume)
    (hφ : Continuous φ) (ht : HasCompactSupport φ) :
    (∫ x, approx n r u x * φ x) = ∫ y, u y * approx n r φ y := by
  unfold approx
  simp_rw [div_mul_eq_mul_div,← mul_div_assoc]
  rw [integral_div,integral_div,swap_even hu ((rho_bump n).shrink_smooth _).continuous
    ((rho_bump n).shrink_compact hr) (even_rho n r) hφ ht]

end PDEWeak.RoughPoisson.Mean
