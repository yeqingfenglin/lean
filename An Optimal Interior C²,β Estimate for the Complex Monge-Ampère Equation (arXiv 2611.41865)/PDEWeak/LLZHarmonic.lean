import InteriorCMA.TraceIdentity
import InteriorCMA.GreenRegularity
import PDEWeak.HarmonicPolynomial

/-!
# Interior derivative estimates for harmonic replacements

The flux formula identifies the mean of a harmonic function on every
interior sphere. Polar integration gives the same identity on balls and
hence for Green averages. Differentiation preserves this identity, also
for derivatives taking values in Banach spaces. Applying a localized
derivative estimate for Green averages three times gives the powers of
the radius used in the harmonic replacement argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Metric MeasureTheory Set Laplacian InteriorCMA InteriorCMA.Regularity
open scoped ContDiff Topology
noncomputable section
namespace PDEWeak
namespace LLZHarmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o x : E} {R r t M : ℝ} {v : E → ℝ}

private theorem sphere_value [Nontrivial E] (hv : ContDiff ℝ 2 v)
    (hr : 0 < r) (hΔ : ∀ y ∈ ball x r, Δ v y = 0) :
    SphereDerivative.mean v x r = v x := by
  have hc : Continuous (SphereDerivative.mean v x) :=
    continuous_iff_continuousAt.mpr fun s => (SphereDerivative.differentiate hv x s).continuousAt
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) r) :
      HasDerivAt (SphereDerivative.mean v x) 0 s := by
    have h := SphereDerivative.derivative (fun _ hf => flux_average hf) hv x hs.1.ne'
    have hzero : ballMean (Δ v) s x = 0 := by
      have h' : (∫ y in closedBall (0:E) 1, Δ v (x+s • y)) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        apply hΔ
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right hs.1.le (by simpa using hy : ‖y‖ ≤ 1)) hs.2
      simp only [ballMean, setAverage_eq, h', smul_zero]
    simpa only [hzero, mul_zero, zero_div] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f' := fun _ => (0:ℝ)) hr.le hc.continuousOn
    (fun s hs => (hd s hs).hasDerivWithinAt) (continuous_const.intervalIntegrable _ _)
  have h0 : SphereDerivative.mean v x 0 = v x := by
    let _ : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
    simp [SphereDerivative.mean, average_const]
  apply sub_eq_zero.mp
  simpa only [h0, intervalIntegral.integral_zero] using h.symm

private theorem polar_zero [Nontrivial E] {w : E → ℝ} (hi : Integrable w volume)
    (hw : ∀ s : ℝ, 0 < s → (∫ θ : sphere (0:E) 1, w (s • (θ:E))
      ∂(volume : Measure E).toSphere) = 0) : (∫ y, w y) = 0 := by
  refine le_antisymm (polar_nonpos hi (fun s hs => (hw s hs).le)) ?_
  have h := polar_nonpos hi.neg (fun s hs => by
    simp only [Pi.neg_apply, integral_neg, hw s hs, neg_zero, le_refl])
  simpa only [Pi.neg_apply, integral_neg, neg_nonpos] using h

theorem ball_value [Nontrivial E] (hv : ContDiff ℝ 2 v)
    (hr : 0 < r) (hΔ : ∀ y ∈ ball x r, Δ v y = 0) :
    ballMean v r x = v x := by
  let B := closedBall (0:E) 1
  let w (y : E) := v (x+r • y) - v x
  have hw : IntegrableOn w B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by
      have hc := hv.continuous
      unfold w
      fun_prop)
  have hz : (∫ y in B, w y) = 0 := by
    rw [← integral_indicator measurableSet_closedBall]
    apply polar_zero (hw.integrable_indicator measurableSet_closedBall)
    intro s hs
    have hmem (θ : sphere (0:E) 1) : s • (θ:E) ∈ B ↔ s ≤ 1 := by
      simp [B, mem_closedBall, norm_smul, Real.norm_of_nonneg hs.le,
        mem_sphere_zero_iff_norm.mp θ.property]
    by_cases hs1 : s ≤ 1
    · have h := sphere_value hv (mul_pos hr hs)
        (fun _ hy => hΔ _ (ball_subset_ball (mul_le_of_le_one_right hr.le hs1) hy))
      let μ := (volume : Measure E).toSphere
      have hp : 0 < μ.real univ :=
        ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
          (measure_ne_top _ _)
      change (⨍ θ : sphere (0:E) 1, v ((r*s) • (θ:E) + x) ∂μ) = v x at h
      rw [average_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hp.ne'] at h
      have hi : Integrable (fun θ : sphere (0:E) 1 => v ((r*s) • (θ:E) + x)) μ := by
        have hc := hv.continuous
        exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
      have he (θ : sphere (0:E) 1) :
          B.indicator w (s • (θ:E)) = v ((r*s) • (θ:E) + x) - v x := by
        rw [indicator_of_mem ((hmem θ).mpr hs1)]
        unfold w
        rw [smul_smul, add_comm x]
      simp_rw [he]
      rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, h, sub_self]
    · have he (θ : sphere (0:E) 1) : B.indicator w (s • (θ:E)) = 0 :=
        indicator_of_notMem (mt (hmem θ).mp hs1) w
      simp [he]
  have hi : IntegrableOn (fun y : E => v (x + r • y)) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by
      have hc := hv.continuous
      fun_prop)
  have hp : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  unfold w at hz
  rw [integral_sub hi (integrableOn_const measure_closedBall_lt_top.ne),
    setIntegral_const, smul_eq_mul, sub_eq_zero] at hz
  unfold ballMean
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hp.ne']
  exact hz


theorem green_value [Nontrivial E] (hv : ContDiff ℝ 2 v)
    (hr : 0 < r) (hΔ : ∀ y ∈ ball x r, Δ v y = 0) :
    G v r x = v x := by
  have h (s : ℝ) (hs : s ∈ Ioo (0:ℝ) r) : ballMean v s x = v x :=
    ball_value hv hs.1 (fun _ hy => hΔ _ (ball_subset_ball hs.2.le hy))
  rw [G_real hv.continuous hr.le]
  exact le_antisymm
    (green_upper hr (radial_integrable hv.continuous x r) (fun s hs => (h s hs).le))
    (green_lower hr (radial_integrable hv.continuous x r) (fun s hs => (h s hs).ge))

section Banach

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F}

/-- A fixed point of Green averaging at a single scale has continuous
derivatives of every order, since its first derivative is again fixed. -/
theorem smooth_fixed (hu : Continuous u) (ht : 0 < t) (he : G u t = u) :
    ContDiff ℝ ∞ u := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero => simpa using hu
  | succ k ih =>
    have h : ContDiff ℝ 1 u := he ▸ G_one hu ht
    obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp h
    have hD : G (fderiv ℝ u) t = fderiv ℝ u := by
      funext y
      exact ((G_deriv hd hc t y).fderiv.symm.trans
        (congrArg (fun f => fderiv ℝ f y) he))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨hd, by simp, ih hc hD⟩

private def Fixed (u : E → F) (o : E) (R t : ℝ) : Prop :=
  ∀ y, dist y o + t < R → G u t y = u y

omit [CompleteSpace F] in
private theorem Fixed.deriv (h : Fixed u o R t) (hu : ContDiff ℝ 1 u) :
    Fixed (fderiv ℝ u) o R t := by
  intro y hy
  have he : G u t =ᶠ[𝓝 y] u := by
    filter_upwards [isOpen_ball.eventually_mem
      (mem_ball.mpr (show dist y o < R-t by linarith))] with z hz
    exact h z (by linarith [mem_ball.mp hz])
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp hu
  exact (G_deriv hd hc t y).fderiv.symm.trans he.fderiv_eq

private theorem Fixed.bound (h : Fixed u o R t) (hu : Continuous u) (ht : 0 < t)
    (hM : 0 ≤ M) {s : ℝ} (hs : s ≤ R) (hb : ∀ y ∈ closedBall o s, ‖u y‖ ≤ M)
    (hx : x ∈ closedBall o (s - 2*t)) :
    ‖fderiv ℝ u x‖ ≤ (4 * ((Module.finrank ℝ E : ℝ) + 1) / t) * M := by
  let φ : ContDiffBump x := ⟨3*t/2, 2*t, by positivity, by linarith⟩
  let w (y : E) := φ y • u y
  have hw : Continuous w := φ.continuous.smul hu
  have hwM (y : E) : ‖w y‖ ≤ M := by
    by_cases hy : y ∈ closedBall o s
    · unfold w
      rw [norm_smul, Real.norm_of_nonneg φ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (hb y hy)
    · have hxy : φ.rOut ≤ dist y x := by
        change 2*t ≤ dist y x
        rw [mem_closedBall, not_le] at hy
        linarith [dist_triangle y x o, mem_closedBall.mp hx]
      simpa only [w, φ.zero_of_le_dist hxy, zero_smul, norm_zero] using hM
  have he : G w t =ᶠ[𝓝 x] u := by
    filter_upwards [ball_mem_nhds x (half_pos ht)] with y hy
    rw [← h y (by linarith [dist_triangle y x o, mem_ball.mp hy, mem_closedBall.mp hx])]
    unfold G
    congr 1
    apply setIntegral_congr_fun (compact_region E t).measurableSet
    intro z hz
    have hzy : dist (y + z.1 • z.2) y ≤ t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hz.1.1]
      exact (mul_le_of_le_one_right hz.1.1 (by simpa using hz.2 : ‖z.2‖ ≤ 1)).trans hz.1.2
    have hzφ : y + z.1 • z.2 ∈ closedBall x φ.rIn := by
      change y + z.1 • z.2 ∈ closedBall x (3*t/2)
      rw [mem_closedBall]
      linarith [dist_triangle (y+z.1 • z.2) y x, mem_ball.mp hy]
    simp only [w, φ.one_of_mem_closedBall hzφ, one_smul]
  rw [← he.fderiv_eq]
  exact G_deriv_bound hw hM hwM ht x

end Banach

theorem smooth_of_harmonic [Nontrivial E] (hv : ContDiff ℝ 2 v)
    (hΔ : ∀ x, Δ v x = 0) : ContDiff ℝ ∞ v :=
  smooth_fixed hv.continuous zero_lt_one
    (funext fun _ => green_value hv zero_lt_one (fun y _ => hΔ y))

end LLZHarmonic

open LLZHarmonic

/-- The approximation by global harmonic functions can be chosen smooth. -/
theorem harmonic_approx_sphere_smooth {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (u : E → ℝ) (hu : Continuous u) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, Δ v x = 0) ∧
      ∀ x ∈ sphere (0:E) r, |u x - v x| ≤ ε := by
  obtain ⟨v,hv,hΔ,hb⟩ := harmonic_approx_sphere u hu hr hε
  exact ⟨v, smooth_of_harmonic hv hΔ, hΔ, hb⟩

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

-- Supply the standard operator norm explicitly for the third derivative.
local instance thirdOpNorm : Norm (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := E)
    (F := E →L[ℝ] E →L[ℝ] ℝ)

/-- Scale-invariant estimates with harmonicity assumed only in the open
ball. The constant is chosen before the function, centre and scale. -/
theorem harmonic_derivative_bounds_local :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ 2 v →
      ∀ (o : E) (r M : ℝ), 0 < r → 0 ≤ M → (∀ x ∈ ball o r, Δ v x = 0) →
      (∀ x ∈ closedBall o r, |v x| ≤ M) → ∀ x ∈ closedBall o (r/2),
      ‖fderiv ℝ v x‖ ≤ C*M/r ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C*M/r^2 ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ C*M/r^3 := by
  let K := 48 * ((Module.finrank ℝ E : ℝ) + 1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K + K^2 + K^3, by positivity, ?_⟩
  intro v hv o r M hr hM hΔ hb x hx
  let t := r/12
  have ht : 0 < t := by unfold t; positivity
  have hfix : Fixed v o r t := by
    intro y hy
    apply green_value hv ht
    intro z hz
    apply hΔ
    rw [mem_ball]
    linarith [mem_ball.mp hz, dist_triangle z y o]
  have hv' := hv.fderiv_right (m := 1) (by norm_num)
  have hD := hfix.deriv (hv.of_le (by norm_num))
  have hDD := hD.deriv hv'
  have h0 (y : E) (hy : y ∈ closedBall o r) : ‖v y‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hb y hy
  have hscale : 4 * ((Module.finrank ℝ E : ℝ) + 1) / t = K / r := by
    unfold K t
    field_simp
    ring
  have h1 (y : E) (hy : y ∈ closedBall o (r-2*t)) :
      ‖fderiv ℝ v y‖ ≤ K * M / r := by
    have h := hfix.bound hv.continuous ht hM le_rfl h0 hy
    rw [hscale, div_mul_eq_mul_div] at h
    exact h
  have h2 (y : E) (hy : y ∈ closedBall o (r-2*t-2*t)) :
      ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ K^2 * M / r^2 := by
    have h := hD.bound hv'.continuous ht (by positivity) (by linarith) h1 hy
    rw [hscale] at h
    exact h.trans_eq (by field_simp)
  have h3 (y : E) (hy : y ∈ closedBall o (r-2*t-2*t-2*t)) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ K^3 * M / r^3 := by
    have h := hDD.bound (hv'.continuous_fderiv one_ne_zero) ht (by positivity)
      (by linarith) h2 hy
    rw [hscale] at h
    exact h.trans_eq (by field_simp)
  have h1x := h1 x (closedBall_subset_closedBall (by unfold t; linarith : r/2 ≤ r-2*t) hx)
  have h2x := h2 x (closedBall_subset_closedBall
    (by unfold t; linarith : r/2 ≤ r-2*t-2*t) hx)
  have h3x := h3 x (closedBall_subset_closedBall
    (by unfold t; linarith : r/2 ≤ r-2*t-2*t-2*t) hx)
  refine ⟨h1x.trans ?_, h2x.trans ?_, h3x.trans ?_⟩
  all_goals
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hM
    linarith [sq_nonneg K, pow_pos hK 3]

/-- Derivative bounds for the entire harmonic functions used in approximation. -/
theorem harmonic_derivative_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ ∞ v → (∀ x, Δ v x = 0) →
      ∀ (o : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ x ∈ closedBall o r, |v x| ≤ M) → ∀ x ∈ closedBall o (r/2),
      ‖fderiv ℝ v x‖ ≤ C*M/r ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C*M/r^2 ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ C*M/r^3 := by
  obtain ⟨C,hC,h⟩ := harmonic_derivative_bounds_local E
  exact ⟨C,hC,fun v hv hΔ o r M hr hM =>
    h v (contDiff_infty.mp hv 2) o r M hr hM (fun x _ => hΔ x)⟩

end PDEWeak
