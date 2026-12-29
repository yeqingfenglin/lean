import CheegerColding.RawVolume

/-!
# Power bounds on bounded regions of a Ricci limit

A single positive unit ball and relative comparison give a quantitative
lower density bound everywhere on bounded sets. The hypotheses for the
upper density bound apply to ordinary, unnormalized volume.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [ProperSpace Y]
  {o : Y} {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {K : ℝ} {n : ℕ}

theorem RelativeVolumeComparison.lower_power
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (ho : 0 < μ.real (ball o 1)) {R : ℝ} (hR : 0 < R)
    {x : Y} (hx : x ∈ closedBall o R) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    μ.real (ball o 1) * euclideanUnitBallVolume n / modelVolume n (K^2) (R+1) * r^n ≤
      μ.real (ball x r) := by
  have hsub : ball o 1 ⊆ ball x (R+1) := by
    intro y hy
    apply mem_ball.mpr
    linarith only [dist_triangle y o x,dist_comm o x,mem_ball.mp hy,mem_closedBall.mp hx]
  have h₀ := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  have h₁ := modelVolume_zero_le (n := n) (sq_nonneg K) hr.le
  rw [modelVolume_zero_curvature hn] at h₁
  rw [div_mul_eq_mul_div,div_le_iff₀ (modelVolume_pos hn (sq_nonneg K) (by positivity)),
    mul_assoc]
  refine le_trans ?_ (h x hr (by linarith : r ≤ R+1))
  exact mul_le_mul h₀ h₁ (mul_nonneg (euclideanUnitBallVolume_nonneg _) (pow_nonneg hr.le _))
    (ho.le.trans h₀)

theorem model_ball_bound (hn : 1 ≤ n) (K : ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    modelVolume n (K^2) r ≤
      euclideanUnitBallVolume n * Real.exp ((n-1:ℕ)*(Real.sqrt (K^2)*R)) * r^n := by
  apply (modelVolume_le_exp_mul_zero (sq_nonneg K) hr).trans
  rw [modelVolume_zero_curvature hn,mul_right_comm (euclideanUnitBallVolume n) (r^n)]
  have h₀ := euclideanUnitBallVolume_nonneg n
  gcongr

theorem RelativeVolumeComparison.lower_power_uniform
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (ho : 0 < μ.real (ball o 1)) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ x ∈ closedBall o R, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal r ^ n ≤ C * μ (ball x r) := by
  let c := μ.real (ball o 1) * euclideanUnitBallVolume n / modelVolume n (K^2) (R+1)
  have hc : 0 < c := div_pos (mul_pos ho (euclideanUnitBallVolume_pos n))
    (modelVolume_pos hn (sq_nonneg K) (by positivity))
  refine ⟨ENNReal.ofReal c⁻¹,by positivity,ENNReal.ofReal_ne_top,?_⟩
  intro x hx r hr hr₁
  have hle : r^n ≤ c⁻¹ * μ.real (ball x r) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
    exact h.lower_power hn ho hR hx hr hr₁
  have ht := ENNReal.ofReal_le_ofReal hle
  rwa [ENNReal.ofReal_pow hr.le,ENNReal.ofReal_mul (by positivity),Measure.real,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne] at ht

theorem upper_power_uniform (hn : 1 ≤ n)
    (hb : ∀ x : Y, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ modelVolume n (K^2) r) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ x : Y, ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ (ball x r) ≤ C * ENNReal.ofReal r ^ n := by
  let c := euclideanUnitBallVolume n * Real.exp ((n-1:ℕ)*(Real.sqrt (K^2)*1))
  have hc : 0 < c := mul_pos (euclideanUnitBallVolume_pos n) (Real.exp_pos _)
  refine ⟨ENNReal.ofReal c,by positivity,ENNReal.ofReal_ne_top,?_⟩
  intro x r hr hr₁
  have h : μ.real (ball x r) ≤ c*r^n := (hb x r hr).trans (model_ball_bound hn K hr.le hr₁)
  have ht := ENNReal.ofReal_le_ofReal h
  rwa [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_pow hr.le] at ht

end CheegerColding
