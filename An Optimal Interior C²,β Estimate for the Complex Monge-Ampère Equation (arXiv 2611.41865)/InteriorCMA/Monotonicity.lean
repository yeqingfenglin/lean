import InteriorCMA.MeasureProfile

/-!
# Monotonicity of the corrected ball averages

Approximate the characteristic function of the open unit ball by
radial smooth cutoffs. The integral derivative formula applies to the
actual locally integrable density. Differentiability of the density
is never needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Density
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x o : E} {r s L : ℝ} {g : E → ℝ} {f : ℝ → ℝ}

theorem Lower.weighted_mono [Nontrivial E] (hl : Lower o g L)
    (hi : IntegrableOn g (ball o 2) volume) (hL : 0 ≤ L)
    (hf : Profile f) (hr : 0 < r) (hrs : r ≤ s) (hsub : closedBall x s ⊆ ball o 2) :
    weighted f g o x r + unitVol E * L / (2*((Module.finrank ℝ E:ℝ)+2)) * r^2 ≤
      weighted f g o x s + unitVol E * L / (2*((Module.finrank ℝ E:ℝ)+2)) * s^2 := by
  let d := Module.finrank ℝ E
  let c := unitVol E * L / (2*((d:ℝ)+2))
  let w (a : ℝ) := weighted f g o x a + c*a^2
  let J (a : ℝ) := ∫ y in ball o 2, g y * (Δ (scaled f x a)) y
  have hd (a : ℝ) (ha : 0 < a) :
      HasDerivAt w (a/(2*a^d)*J a + c*(2*a)) a := by
    have h₂ : HasDerivAt (fun t => c*t^2) (c*(2*a)) a := by
      simpa using (hasDerivAt_pow 2 a).const_mul c
    exact (hf.weighted_deriv hi x ha).add h₂
  have hpos (a : ℝ) (ha : a ∈ Icc r s) := hr.trans_le ha.1
  have hmono : MonotoneOn w (Icc r s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r s)
      (fun a ha => (hd a (hpos _ ha)).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (hpos _ (interior_subset ha))).differentiableAt.differentiableWithinAt)
    intro a ha
    have ha' := hpos _ (interior_subset ha)
    have hs : closedBall x a ⊆ ball o 2 :=
      (closedBall_subset_closedBall (interior_subset ha).2).trans hsub
    have hc : ContDiff ℝ ∞ (scaled f x a) :=
      hf.test_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun y : E => a⁻¹ • (y-x)))
    have h1 : -L*(a^d*(2*unitVol E / ((d:ℝ)+2))) ≤ J a := by
      apply (mul_le_mul_of_nonpos_left (hf.scaled_mass ha' hs) (neg_nonpos.mpr hL)).trans
      exact hl _ hc ((hf.scaled_support x ha').trans hs) (fun y => hf.nonneg _)
    rw [(hd a ha').deriv]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a/(2*a^d))
    have he : a/(2*a^d)*(-L*(a^d*(2*unitVol E / ((d:ℝ)+2)))) + c*(2*a) = 0 := by
      unfold c
      field_simp
      ring
    linarith
  exact hmono (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hrs

theorem weighted_limit (hi : IntegrableOn g (ball o 2) volume) (hs : 0 < s)
    (hsub : closedBall x s ⊆ ball o 2) :
    Tendsto (fun j => weighted (cutoff j) g o x s) atTop
      (𝓝 (unitVol E * ballMean g s x)) := by
  let d := Module.finrank ℝ E
  let p := (ball x s).indicator (fun y => g y / s^d)
  have he : (∫ y in ball o 2, p y) = unitVol E * ballMean g s x := by
    have hclosed : closedBall x s =ᵐ[(volume : Measure E)] ball x s := by
      have hnull : ∀ᵐ y ∂volume, y ∉ sphere x s := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using
          Measure.addHaar_sphere_of_ne_zero volume x hs.ne'
      filter_upwards [hnull] with y hy
      have hne : dist y x ≠ s := hy
      exact propext (show dist y x ≤ s ↔ dist y x < s from
        ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩)
    have hp : 0 < unitVol E :=
      ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    unfold p
    rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_closedBall.trans hsub), integral_div,
      ballMean_eq_setAverage _ _ hs,setAverage_eq,smul_eq_mul,
      Measure.addHaar_real_closedBall _ _ hs.le,setIntegral_congr_set hclosed]
    have hVol : unitVol E = volume.real (ball (0:E) 1) := by
      unfold unitVol
      rw [Measure.addHaar_real_closedBall _ _ zero_le_one,one_pow,one_mul]
    rw [← hVol]
    unfold d
    field_simp
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => |g y| / s^d) _ _
    (hi.abs.div_const _)
  · filter_upwards with y
    by_cases hy : y ∈ ball x s
    · have hdist : ‖y-x‖ < s := by simpa [mem_ball,dist_eq_norm] using hy
      have hq : 0 < 1 - ‖y-x‖^2/s^2 := by
        apply sub_pos.mpr
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (y-x)]
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1/(1 - ‖y-x‖^2/s^2)))] with j hj
      have h1 := (div_le_iff₀ hq).mp hj
      simp [p,indicator_of_mem hy, weight,cutoff,Real.smoothTransition.one_of_one_le h1,d]
      exact div_eq_mul_inv _ _
    · have hdist : s ≤ ‖y-x‖ := by simpa [mem_ball,dist_eq_norm] using hy
      have hq : 1 ≤ ‖y-x‖^2/s^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      apply tendsto_const_nhds.congr'
      filter_upwards with j
      simp [p,indicator_of_notMem hy,weight,(cutoff_profile j).zero _ hq]
  · filter_upwards with j
    have hf := (cutoff_profile j).smooth.continuous
    exact hi.aestronglyMeasurable.mul
      (by unfold weight; fun_prop (disch := positivity) : Continuous (weight (cutoff j) x s)).aestronglyMeasurable
  · filter_upwards with j
    filter_upwards with y
    have hb (q : ℝ) : |cutoff j q| ≤ 1 := abs_le.mpr
      ⟨(cutoff_profile j).low q, ((cutoff_profile j).high q).trans zero_le_one⟩
    rw [Real.norm_eq_abs,abs_mul,weight,abs_div,abs_neg,abs_of_nonneg
      (by positivity : 0 ≤ s^Module.finrank ℝ E),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hb _)) (by positivity)

theorem Lower.ball_mono [Nontrivial E] (hl : Lower o g L)
    (hi : IntegrableOn g (ball o 2) volume) (hL : 0 ≤ L)
    (hr : 0 < r) (hrs : r ≤ s) (hsub : closedBall x s ⊆ ball o 2) :
    ballMean g r x + L*r^2/(2*((Module.finrank ℝ E:ℝ)+2)) ≤
      ballMean g s x + L*s^2/(2*((Module.finrank ℝ E:ℝ)+2)) := by
  let c := unitVol E * L / (2*((Module.finrank ℝ E:ℝ)+2))
  have hr' := weighted_limit hi hr ((closedBall_subset_closedBall hrs).trans hsub)
  have hs' := weighted_limit hi (hr.trans_le hrs) hsub
  have h := le_of_tendsto_of_tendsto
    (hr'.add_const (c*r^2)) (hs'.add_const (c*s^2))
    (Eventually.of_forall fun j => hl.weighted_mono hi hL (cutoff_profile j) hr hrs hsub)
  have hp : 0 < unitVol E :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  apply le_of_mul_le_mul_left _ hp
  unfold c at h
  convert h using 1 <;> ring

end InteriorCMA.Density
