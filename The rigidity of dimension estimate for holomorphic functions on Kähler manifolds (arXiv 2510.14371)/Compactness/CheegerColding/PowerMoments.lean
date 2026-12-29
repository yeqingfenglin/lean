import CheegerColding.RadialMoments

/-!
# Moment convergence for a power law at the center

The scalar weight may depend on the index. In particular the argument
also applies to renormalized volume when the unscaled masses vanish.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (μ i)] {w : ℕ → ℝ}
  {n : ℕ} {c R : ℝ}

omit [∀ i, BorelSpace (X i)] in
theorem tendsto_weighted_volume_integral (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => w i * (μ i).real (ball (p i) r))
      atTop (𝓝 (c*r^n))) (hR : 0 < R) (a : ℕ) :
    Tendsto (fun i => w i * ∫ t in Ioc 0 R, t^a * (μ i).real (ball (p i) t))
      atTop (𝓝 (c * (R^(a+n+1) / ((a:ℝ)+n+1)))) := by
  obtain ⟨M,hM⟩ := (hv R hR).bddAbove_range
  let f (i : ℕ) (t : ℝ) := t^a * (w i * (μ i).real (ball (p i) t))
  have hm (i : ℕ) : Monotone (fun t => (μ i).real (ball (p i) t)) :=
    fun _ _ h => measureReal_mono (ball_subset_ball h)
  have he (i : ℕ) : w i * (∫ t in Ioc 0 R, t^a * (μ i).real (ball (p i) t)) =
      ∫ t in Ioc 0 R, f i t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)
  have hf : c * (R^(a+n+1) / ((a:ℝ)+n+1)) =
      ∫ t in Ioc 0 R, c*t^(a+n) := by
    rw [integral_const_mul,← intervalIntegral.integral_of_le hR.le,integral_pow,
      zero_pow (by omega : a+n+1 ≠ 0),sub_zero,Nat.cast_add]
  simp_rw [he,hf]
  apply tendsto_integral_of_dominated_convergence (fun _ => R^a*M)
  · exact fun i => ((measurable_id.pow_const a).mul
      (measurable_const.mul (hm i).measurable)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := ht.1
    have hn : 0 ≤ w i * (μ i).real (ball (p i) t) := mul_nonneg (hw i) measureReal_nonneg
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hn)]
    exact mul_le_mul (pow_le_pow_left₀ ht'.le ht.2 _)
      ((mul_le_mul_of_nonneg_left (hm i ht.2) (hw i)).trans
        (hM (mem_range_self i))) hn (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [pow_add,← mul_assoc,mul_comm c (t^a),mul_assoc]
    exact (hv t ht.1).const_mul _

theorem tendsto_dist_moment (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => w i * (μ i).real (ball (p i) r))
      atTop (𝓝 (c*r^n))) (hR : 0 < R) (b : ℕ) :
    Tendsto (fun i => w i * ∫ x in ball (p i) R, dist (p i) x ^ b ∂μ i)
      atTop (𝓝 (c*R^n*R^b - b*(c*(R^(n+b)/((n:ℝ)+b))))) := by
  cases b with
  | zero => simpa only [pow_zero,setIntegral_const,smul_eq_mul,mul_one,Nat.cast_zero,
      zero_mul,sub_zero] using hv R hR
  | succ a =>
    have ht := ((hv R hR).mul_const (R^(a+1))).sub
      ((tendsto_weighted_volume_integral hw hv hR a).const_mul ((a:ℝ)+1))
    simp_rw [integral_dist_pow_succ _ _ _ a,mul_sub,← mul_assoc (w _) _ (R^(a+1)),
      mul_left_comm (w _) ((a:ℝ)+1),Nat.cast_succ,← add_assoc (n:ℝ),
      Nat.add_comm n (a+1),Nat.add_right_comm a 1 n,add_comm (n:ℝ) (a:ℝ)]
    exact ht

end CheegerColding