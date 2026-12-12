import InteriorCMA.Green
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Testing the quadratic Green bound against compactly supported functions

A uniform second-order bound on the test function and a common compact
support for its averages give an integrable majorant. This allows a
pointwise Taylor limit in place of uniform convergence.
-/

set_option maxHeartbeats 330000
open Metric MeasureTheory Filter Set Laplacian
open scoped Topology ContDiff
noncomputable section
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f u : E → ℝ} {o : E}

theorem green_neg (u : E → ℝ) (t : ℝ) (x : E) :
    green (-u) t x = -green u t x := by
  simp only [green, ballMean, setAverage_eq, Pi.neg_apply, integral_neg,
    smul_neg, mul_neg, intervalIntegral.integral_neg]

private theorem derivative_lipschitz {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (hD : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖g y - g x‖ ≤ K * dist y x := by
  obtain ⟨K,hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hD.continuous_fderiv one_ne_zero)
  have hk := (norm_nonneg _).trans (hK 0)
  refine ⟨K,hk,fun x y => ?_⟩
  rw [dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hD.differentiable one_ne_zero z) (fun z _ => hK z)
    (mem_univ x) (mem_univ y)

private theorem test_upper (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ x, green f t x - f x ≤ K * t^2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨K,hk,hle⟩ := derivative_lipschitz hD (hc.fderiv ℝ)
  refine ⟨K,hk,fun t ht x => ?_⟩
  have he : ∀ y ∈ closedBall x t, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * dist y x ^ (1:ℝ) :=
    fun y _ => by rw [Real.rpow_one]; exact hle x y
  have htay := green_taylor_upper (x := x) hf.continuous ht hk (zero_le_one : (0:ℝ) ≤ 1)
    (fun y _ => hf.differentiable (by norm_num) y) he
  rw [Real.rpow_add ht, Real.rpow_one, ← sq] at htay
  exact htay

theorem test_quotient_bound (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ x, |(green f t x - f x) / t^2| ≤ K := by
  obtain ⟨A,hA,ha⟩ := test_upper hf hc
  obtain ⟨B,_,hb⟩ := test_upper (f := -f) hf.neg hc.neg
  refine ⟨max A B, hA.trans (le_max_left _ _), fun t ht x => ?_⟩
  rw [abs_div, abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (by positivity)]
  have h₁ := hb t ht x
  rw [green_neg, Pi.neg_apply] at h₁
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg t)]
  · exact (ha _ ht _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

theorem test_outside (hf : Continuous f) (hs : Function.support f ⊆ ball o 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {x : E} (hx : x ∉ closedBall o 2) :
    green f t x = 0 ∧ f x = 0 := by
  have hz : ∀ y ∈ closedBall x t, f y = 0 := by
    intro y hy
    by_contra hn
    have hm := mem_ball.mp (hs hn)
    rw [mem_closedBall, dist_comm] at hy
    exact hx (mem_closedBall.mpr (by linarith [dist_triangle x y o]))
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) : ballMean f s x = 0 := by
    rw [ballMean, setAverage_eq]
    have h0 : (∫ y in closedBall (0:E) 1, f (x + s • y)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun _ hy => hz _ (shifted_mem hs hy)
    rw [h0,smul_zero]
  exact ⟨le_antisymm
    (green_upper ht (radial_integrable hf _ _) fun s h => (he s h).le)
    (green_lower ht (radial_integrable hf _ _) fun s h => (he s h).ge),
    hz _ (mem_closedBall_self ht.le)⟩

/-- Transfer the pointwise Green quotient limit to an integral test. -/
theorem tendsto_test_integrals (hu : Continuous u) (hf : ContDiff ℝ 2 f)
    (hs : Function.support f ⊆ ball o 1) {q : E → ℝ}
    (hl : ∀ x, Tendsto (fun t : ℝ => (green f t x - f x) / t^2) (𝓝[>] 0) (𝓝 (q x))) :
    Tendsto (fun t : ℝ => ∫ x, u x * ((green f t x - f x) / t^2))
      (𝓝[>] 0) (𝓝 (∫ x, u x * q x)) := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 1)
    (hs.trans ball_subset_closedBall)
  obtain ⟨K,_,hK⟩ := test_quotient_bound hf hc
  let b := (closedBall o 2).indicator (fun x => |u x| * K)
  have hi : Integrable b volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact (hu.abs.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply tendsto_integral_filter_of_dominated_convergence b _ _ hi
  · exact Eventually.of_forall fun x => (hl x).const_mul (u x)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hu.mul (((continuous_green hf.continuous (le_of_lt ht)).sub hf.continuous).div_const
      (t^2))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ closedBall o 2
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, show b x = _ from indicator_of_mem hx _]
      exact mul_le_mul_of_nonneg_left (hK t ht x) (abs_nonneg _)
    · obtain ⟨h₁,h₂⟩ := test_outside hf.continuous hs ht (le_of_lt ht') hx
      simp [h₁,h₂,b,hx]


/-- Bounds for the normalized error after multiplying by a positive test. -/
theorem integral_test_bounds (hu : Continuous u) (hf : Continuous f)
    (hs : Function.support f ⊆ ball o 1) (hp : ∀ x, 0 ≤ f x)
    {C t : ℝ} (ht : 0 < t)
    (he : ∀ x ∈ ball o 1, 0 ≤ green u t x - u x ∧ green u t x - u x ≤ C*t^2) :
    (∫ x, f x * ((green u t x - u x) / t^2)) ∈ Icc 0 (C * ∫ x, f x) := by
  let F := fun x => f x * ((green u t x - u x) / t^2)
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 1)
    (hs.trans ball_subset_closedBall)
  have hi : Integrable F volume :=
    (hf.mul (((continuous_green hu ht.le).sub hu).div_const _)).integrable_of_hasCompactSupport
      hc.mul_right
  have hb (x : E) : 0 ≤ F x ∧ F x ≤ C * f x := by
    by_cases hx : f x = 0
    · simp [F,hx]
    obtain ⟨ha,hb⟩ := he x (hs hx)
    exact ⟨mul_nonneg (hp x) (div_nonneg ha (sq_nonneg _)),
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < t^2)).mpr hb)
        (hp x)).trans_eq (mul_comm _ _)⟩
  refine ⟨integral_nonneg (fun x => (hb x).1), ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi ((hf.integrable_of_hasCompactSupport hc).const_mul C) fun x => (hb x).2

/-- Distributional Laplacian bounds from symmetry and the test function limit. -/
theorem distributional_of_test_limit (hu : Continuous u) (hf : ContDiff ℝ 2 f)
    (hs : Function.support f ⊆ ball o 1) (hp : ∀ x, 0 ≤ f x)
    {C : ℝ} (he : ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ x ∈ ball o 1,
      0 ≤ green u t x - u x ∧ green u t x - u x ≤ C*t^2)
    (hsym : ∀ t : ℝ, 0 < t → (∫ x, f x * ((green u t x - u x) / t^2)) =
      ∫ x, u x * ((green f t x - f x) / t^2))
    (hl : ∀ x, Tendsto (fun t : ℝ => (green f t x - f x) / t^2) (𝓝[>] 0)
      (𝓝 (Δ f x / (4 * ((Module.finrank ℝ E : ℝ) + 2))))) :
    0 ≤ (∫ x, u x * Δ f x) ∧
      (∫ x, u x * Δ f x) ≤ 4 * ((Module.finrank ℝ E : ℝ) + 2) * C * ∫ x, f x := by
  let d := 4 * ((Module.finrank ℝ E : ℝ) + 2)
  have hd : 0 < d := by unfold d; positivity
  have ht := tendsto_test_integrals hu hf hs hl
  have hi : (∫ x, u x * (Δ f x / d)) ∈ Icc 0 (C * ∫ x, f x) := by
    apply isClosed_Icc.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [← hsym t ht]
    exact integral_test_bounds hu hf.continuous hs hp ht (he t ht (le_of_lt ht'))
  simp_rw [← mul_div_assoc, integral_div] at hi
  rw [mem_Icc, le_div_iff₀ hd, zero_mul, div_le_iff₀ hd] at hi
  exact ⟨hi.1, hi.2.trans_eq (by unfold d; ring)⟩

end InteriorCMA
