import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial cutoffs for the divergence theorem

Adapted from HongyuChern/KE-ball-symmetry-lean, modules RadialGreen,
BallCutoff, BallCutoffLocal, BallBoundaryKernel and BallGreen (Apache-2.0).
The cutoff and the two concentration limits are generalized here to
arbitrary finite-dimensional real inner product spaces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace InteriorCMA.Flux

noncomputable def ballCutoffProfile (ε s : ℝ) : ℝ :=
  Real.smoothTransition ((1 + ε - s) / ε)

theorem ballCutoffProfile_contDiff (ε : ℝ) : ContDiff ℝ ∞ (ballCutoffProfile ε) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const ε)

theorem ballCutoffProfile_nonneg (ε s : ℝ) : 0 ≤ ballCutoffProfile ε s :=
  Real.smoothTransition.nonneg _

theorem ballCutoffProfile_le_one (ε s : ℝ) : ballCutoffProfile ε s ≤ 1 :=
  Real.smoothTransition.le_one _

theorem ballCutoffProfile_eq_one {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 1) :
    ballCutoffProfile ε s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hε).mpr
  linarith

theorem ballCutoffProfile_eq_zero {ε s : ℝ} (hε : 0 < ε) (hs : 1 + ε ≤ s) :
    ballCutoffProfile ε s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hε.le

noncomputable def radialBallCutoff (ε r : ℝ) : ℝ :=
  ballCutoffProfile ε (r ^ 2)

noncomputable def ballBoundaryKernel (ε r : ℝ) : ℝ :=
  -deriv (radialBallCutoff ε) r

theorem radialBallCutoff_contDiff (ε : ℝ) : ContDiff ℝ ∞ (radialBallCutoff ε) :=
  (ballCutoffProfile_contDiff ε).comp (contDiff_id.pow 2)

theorem ballBoundaryKernel_continuous (ε : ℝ) : Continuous (ballBoundaryKernel ε) :=
  ((radialBallCutoff_contDiff ε).continuous_deriv (by simp)).neg

theorem ballCutoffProfile_antitone {ε : ℝ} (hε : 0 < ε) :
    Antitone (ballCutoffProfile ε) := by
  intro a b hab
  apply Real.smoothTransition.monotone
  apply (div_le_div_iff_of_pos_right hε).mpr
  linarith

theorem ballBoundaryKernel_eq (ε r : ℝ) :
    ballBoundaryKernel ε r = -2 * r * deriv (ballCutoffProfile ε) (r ^ 2) := by
  have h := (((ballCutoffProfile_contDiff ε).differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r
    ((hasDerivAt_id r).pow 2)
  change HasDerivAt (radialBallCutoff ε) _ r at h
  have hd : deriv (radialBallCutoff ε) r =
      deriv (ballCutoffProfile ε) (r ^ 2) * (2 * r) := by
    simpa using h.deriv
  rw [ballBoundaryKernel, hd]
  ring

theorem ballBoundaryKernel_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ ballBoundaryKernel ε r := by
  rw [ballBoundaryKernel_eq]
  exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith)
    (ballCutoffProfile_antitone hε).deriv_nonpos

theorem ballBoundaryKernel_eq_zero_of_le {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ballBoundaryKernel ε r = 0 := by
  have hval : radialBallCutoff ε r = 1 :=
    ballCutoffProfile_eq_one hε (by nlinarith)
  have hmax : IsLocalMax (radialBallCutoff ε) r := by
    apply Eventually.of_forall
    intro y
    rw [hval]
    exact ballCutoffProfile_le_one ε (y ^ 2)
  simp only [ballBoundaryKernel, hmax.deriv_eq_zero, neg_zero]

theorem ballBoundaryKernel_eq_zero_of_ge {ε r : ℝ}
    (hε : 0 < ε) (hr : 1 + ε ≤ r) :
    ballBoundaryKernel ε r = 0 := by
  have hval : radialBallCutoff ε r = 0 :=
    ballCutoffProfile_eq_zero hε (by nlinarith)
  have hmin : IsLocalMin (radialBallCutoff ε) r := by
    apply Eventually.of_forall
    intro y
    rw [hval]
    exact ballCutoffProfile_nonneg ε (y ^ 2)
  simp only [ballBoundaryKernel, hmin.deriv_eq_zero, neg_zero]

theorem integral_ballBoundaryKernel {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ r in Icc (0 : ℝ) 2, ballBoundaryKernel ε r = 1 := by
  have hd : ∫ r in (0 : ℝ)..2, deriv (radialBallCutoff ε) r =
      radialBallCutoff ε 2 - radialBallCutoff ε 0 := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro x hx
      exact (radialBallCutoff_contDiff ε).differentiable (by simp) x
    · exact ((radialBallCutoff_contDiff ε).continuous_deriv (by simp)).intervalIntegrable _ _
  have hzero : radialBallCutoff ε 0 = 1 :=
    ballCutoffProfile_eq_one hε (by norm_num)
  have htwo : radialBallCutoff ε 2 = 0 :=
    ballCutoffProfile_eq_zero hε (by nlinarith)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  simp only [ballBoundaryKernel, intervalIntegral.integral_neg, hd, hzero, htwo]
  norm_num

theorem ballBoundaryKernel_tendstoUniformlyOn {u : Set ℝ}
    (hu : IsOpen u) (h1 : (1 : ℝ) ∈ u) :
    TendstoUniformlyOn
      (fun k : ℕ => ballBoundaryKernel (1 / ((k : ℝ) + 1))) 0 atTop
      (Icc 0 2 \ u) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h1)
  have hsmall : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < δ :=
    (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 _ hδ
  refine tendstoUniformlyOn_iff.mpr fun η hη => ?_
  filter_upwards [hsmall] with k hk r hr
  have heq : ballBoundaryKernel (1 / ((k : ℝ) + 1)) r = 0 := by
    by_cases hr1 : r ≤ 1
    · exact ballBoundaryKernel_eq_zero_of_le (by positivity) hr.1.1 hr1
    · apply ballBoundaryKernel_eq_zero_of_ge (by positivity)
      have hnot : ¬ r < 1 + δ := by
        intro hlt
        apply hr.2
        apply hball
        simp only [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < r - 1)]
        linarith
      linarith
  simpa only [Pi.zero_apply, heq, dist_self] using hη

/-- The true radial derivative kernel evaluates integrable test functions at
radius one when they are continuous there. -/
theorem tendsto_integral_ballBoundaryKernel {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 2) volume) (hgc : ContinuousWithinAt g (Icc 0 2) 1) :
    Tendsto (fun k : ℕ =>
      ∫ r in Icc (0 : ℝ) 2, ballBoundaryKernel (1 / ((k : ℝ) + 1)) r * g r)
      atTop (𝓝 (g 1)) := by
  have hi : Tendsto (fun k : ℕ =>
      ∫ r in Icc (0 : ℝ) 2, ballBoundaryKernel (1 / ((k : ℝ) + 1)) r)
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro k
    symm
    exact integral_ballBoundaryKernel (by positivity) (by
      apply (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) k])
  have h := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (φ := fun k : ℕ => ballBoundaryKernel (1 / ((k : ℝ) + 1))) (l := atTop) (μ := volume)
    measurableSet_Icc measurableSet_Icc (Subset.rfl) self_mem_nhdsWithin
    (isCompact_Icc.measure_lt_top.ne)
    (Eventually.of_forall (fun (k : ℕ) r (hr : r ∈ Icc (0 : ℝ) 2) =>
      ballBoundaryKernel_nonneg (by positivity : 0 < 1 / ((k : ℝ) + 1)) hr.1))
    (fun _ hu h1 => ballBoundaryKernel_tendstoUniformlyOn hu h1) hi
    (Eventually.of_forall (fun (k : ℕ) =>
      (ballBoundaryKernel_continuous (1 / ((k : ℝ) + 1))).aestronglyMeasurable))
    hg hgc
  simpa only [smul_eq_mul] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A cutoff that vanishes beyond a fixed squared radius has genuinely compact
support after composition with the squared Euclidean norm. -/
theorem hasCompactSupport_radialCutoff {χ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hχzero : ∀ s : ℝ, R ^ 2 ≤ s → χ s = 0) :
    HasCompactSupport (fun x : E => χ (‖x‖ ^ 2)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
  intro x hx
  by_contra hnot
  have hnorm : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
  exact hx (hχzero (‖x‖ ^ 2) (by nlinarith [norm_nonneg x]))

theorem ballCutoff_deriv_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun x : E => deriv (ballCutoffProfile ε) (‖x‖ ^ 2)) := by
  apply hasCompactSupport_radialCutoff (R := 1 + ε) (by linarith)
  intro s hs
  have hzero : ballCutoffProfile ε s = 0 :=
    ballCutoffProfile_eq_zero hε (by nlinarith)
  have hmin : IsLocalMin (ballCutoffProfile ε) s := by
    apply Eventually.of_forall
    intro y
    rw [hzero]
    exact ballCutoffProfile_nonneg ε y
  exact hmin.deriv_eq_zero

theorem ballCutoff_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun x : E => ballCutoffProfile ε (‖x‖ ^ 2)) := by
  apply hasCompactSupport_radialCutoff (R := 1 + ε) (by linarith)
  intro s hs
  apply ballCutoffProfile_eq_zero hε
  nlinarith

omit [FiniteDimensional ℝ E] in
theorem ballCutoff_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (fun x : E => ballCutoffProfile ε (‖x‖ ^ 2)) :=
  (ballCutoffProfile_contDiff ε).comp (contDiff_norm_sq ℝ)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem ballCutoff_tendsto_indicator (f : E → ℝ) (x : E) :
    Tendsto (fun k : ℕ => ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x)
      atTop (𝓝 ((closedBall (0 : E) 1).indicator f x)) := by
  by_cases hx : x ∈ closedBall (0 : E) 1
  · have hnorm : ‖x‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hs : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hprof (k : ℕ) :
        ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) = 1 :=
      ballCutoffProfile_eq_one (by positivity) hs
    simpa only [hprof, one_mul, Set.indicator_of_mem hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
  · have hnorm : 1 < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hs : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
    have hsmall : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ‖x‖ ^ 2 - 1 :=
      (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 _ hs
    have heq : (fun k : ℕ =>
        ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x) =ᶠ[atTop]
          fun _ => (0 : ℝ) := by
      filter_upwards [hsmall] with k hk
      rw [ballCutoffProfile_eq_zero (by positivity) (by linarith), zero_mul]
    rw [Set.indicator_of_notMem hx]
    exact tendsto_const_nhds.congr' heq.symm

variable [MeasurableSpace E] [BorelSpace E]

/-- The volume side of a sharp-ball limit, for every actual `L¹` function.
No conclusion about the derivative-weighted boundary term is assumed. -/
theorem tendsto_integral_ballCutoff {f : E → ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun k : ℕ =>
      ∫ x, ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x)
      atTop (𝓝 (∫ x in closedBall (0 : E) 1, f x)) := by
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun x : E => ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x) volume :=
    (ballCutoff_contDiff (E := E) _).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hbound (k : ℕ) : ∀ᵐ x : E ∂volume,
      ‖ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x‖ ≤ ‖f x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (ballCutoffProfile_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ballCutoffProfile_le_one _ _)
  have h := tendsto_integral_of_dominated_convergence (fun x : E => ‖f x‖)
    hmeas hf.norm hbound (Filter.Eventually.of_forall (ballCutoff_tendsto_indicator f))
  simpa only [integral_indicator (show MeasurableSet (closedBall (0 : E) 1) from
    Metric.isClosed_closedBall.measurableSet)] using h

theorem tendsto_integral_ballCutoff_of_integrableOn {R : ℝ} (hR : 1 < R)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.closedBall (0 : E) R) volume) :
    Tendsto (fun k : ℕ =>
      ∫ x, ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) * f x)
      atTop (𝓝 (∫ x in closedBall (0 : E) 1, f x)) := by
  let F : E → ℝ := (Metric.closedBall (0 : E) R).indicator f
  have hF : Integrable F volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hf
  have hsub : closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E) R := by
    intro x hx
    exact Metric.closedBall_subset_closedBall hR.le hx
  have hint : (∫ x in closedBall (0 : E) 1, F x) = ∫ x in closedBall (0 : E) 1, f x := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro x hx
    exact Set.indicator_of_mem (hsub hx) f
  have hlim := tendsto_integral_ballCutoff hF
  rw [hint] at hlim
  have hsmall : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < R - 1 :=
    (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 _ (by linarith)
  apply hlim.congr'
  filter_upwards [hsmall] with k hk
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · simp only [F, Set.indicator_of_mem hx]
  · have hnorm : R < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hz : ballCutoffProfile (1 / ((k : ℝ) + 1)) (‖x‖ ^ 2) = 0 :=
      ballCutoffProfile_eq_zero (by positivity) (by nlinarith)
    simp only [hz, zero_mul]

end InteriorCMA.Flux
