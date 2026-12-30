import KahlerRigidity.FiniteFibersCutoff
import Mathlib.Analysis.PSeries

/-!
# Vanishing flux across geometric annuli

A possible logarithmic loss in an energy estimate is harmless. A
nonzero limiting flux would force at least a harmonic series of
Jacobian mass in pairwise disjoint shells.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

open Set Filter MeasureTheory Metric
open scoped Topology Function

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

private theorem harmonic_obstruction {a b : ℕ → ℝ} {L C : ℝ}
    (hc : 0 ≤ C) (hs : Summable b) (ht : Tendsto a atTop (𝓝 L))
    (h : ∀ (k : ℕ) (t : ℝ), 0 < t → 2*t*|a k| ≤ t^2 * b k + C * (k+1)) :
    L = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  let A := (C+1)/|L|
  have hA : 0 < A := by unfold A; positivity
  have heq : A * |L| = C + 1 := div_mul_cancel₀ _ hp.ne'
  have hle : ∀ᶠ k : ℕ in atTop, ‖1 / ((k:ℝ)+1)‖ ≤ A^2*b k := by
    filter_upwards [ht.abs.eventually (lt_mem_nhds (half_lt_self hp))] with k hk
    have hk' : 0 < (k:ℝ)+1 := by positivity
    have hh := h k (A*(k+1)) (by positivity)
    have he : 1 ≤ A^2 * ((k:ℝ)+1) * b k := by
      have h₁ : 2*A*|a k| ≤ A^2*((k:ℝ)+1)*b k+C := by
        apply le_of_mul_le_mul_right _ hk'
        linear_combination hh
      have h₂ : A * |L| ≤ 2*A*|a k| := by nlinarith [mul_lt_mul_of_pos_left hk hA]
      linarith
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ hk']
    exact he.trans_eq (by ring)
  have hsum : Summable (fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)) :=
    (hs.mul_left (A^2)).of_norm_bounded_eventually_nat hle
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hsum))

private theorem flux_young {u v w t : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hb : u^2 ≤ v*w) : 2*t*|u| ≤ t^2*v + w := by
  have ht := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  have hh : (2*t*|u|)^2 ≤ (t^2*v + w)^2 := by
    rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg (t^2*v - w)]
  exact le_of_sq_le_sq hh (by positivity)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

def annulus₆ (p : X) (k : ℕ) : Set X :=
  ball p (6^(k+1)) \ ball p (6^k)

theorem annulus₆_measurable (p : X) (k : ℕ) : MeasurableSet (annulus₆ p k) :=
  measurableSet_ball.diff measurableSet_ball

omit [MeasurableSpace X] [BorelSpace X] in
theorem annulus₆_disjoint (p : X) : Pairwise (Disjoint on annulus₆ p) := by
  have h (i j : ℕ) (hij : i < j) : Disjoint (annulus₆ p i) (annulus₆ p j) := by
    apply disjoint_left.mpr
    exact fun x hx hy => hy.2
      (ball_subset_ball (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hij) hx.1)
  intro i j hij
  rcases hij.lt_or_gt with h'|h'
  · exact h i j h'
  · exact (h j i h').symm

theorem limit_flux_zero (p : X) {J Φ : X → ℝ} (hj : Integrable J μ)
    (hJ : ∀ x, 0 ≤ J x) (hΦ : ∀ x, 0 ≤ Φ x)
    (hi : ∀ k : ℕ, IntegrableOn Φ (ball p (6^(k+1))) μ)
    {C : ℝ} (hc : 0 ≤ C) (he : ∀ k : ℕ,
      (∫ x in ball p (6^(k+1)), Φ x ∂μ) ≤ C * (k+1) * (6^k)^2)
    (u : ℕ → X → ℝ) (hu : ∀ k, Integrable (u k) μ)
    {L : ℝ} (hl : Tendsto (fun k => ∫ x, u k x ∂μ) atTop (𝓝 L))
    (h₀ : ∀ k x, x ∉ annulus₆ p k → u k x = 0)
    (hb : ∀ k x, (u k x)^2 ≤ J x * (Φ x / (6^k)^2)) :
    L = 0 := by
  have hs := (hasSum_integral_iUnion (annulus₆_measurable p) (annulus₆_disjoint p)
    hj.integrableOn).summable
  apply harmonic_obstruction hc hs hl
  intro k t ht
  let A := annulus₆ p k
  let B := ball p (6^(k+1))
  have ha : MeasurableSet A := annulus₆_measurable _ _
  have hB : MeasurableSet B := measurableSet_ball
  have h₁ := (hj.indicator ha).const_mul (t^2)
  have h₂ := ((hi k).integrable_indicator hB).div_const (((6:ℝ)^k)^2)
  have h₃ : ∀ x, 2*t*|u k x| ≤ t^2 * A.indicator J x + B.indicator Φ x / (6^k)^2 := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ B from hx.1)]
      exact flux_young (hJ x) (div_nonneg (hΦ x) (sq_nonneg _)) (hb k x)
    · rw [h₀ k x hx,abs_zero,mul_zero,indicator_of_notMem hx,mul_zero,zero_add]
      exact div_nonneg (indicator_nonneg (fun x _ => hΦ x) _) (sq_nonneg _)
  have h₄ := integral_mono ((hu k).abs.const_mul (2*t)) (h₁.add h₂) h₃
  simp only [Pi.add_apply] at h₄
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_div,
    integral_indicator ha,integral_indicator measurableSet_ball] at h₄
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity : 0 ≤ 2*t)).trans
    (h₄.trans ?_)
  exact add_le_add_right ((div_le_iff₀ (by positivity)).mpr (he k)) _

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
