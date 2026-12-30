import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth and local decay of exponential weights
-/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {X : Type*} [MetricSpace X] {p q : X} {W : X → ℝ} {A a b K : ℝ}

theorem polynomial_exponential (ha : 0 < a)
    (hW : ∀ x, W x ≤ A + K * Real.log (1+dist p x)) (b : ℝ) :
    ∃ (D : ℕ) (N : ℝ), 0 < N ∧
      ∀ x, Real.exp (a * W x + b) ≤ N * (1+dist p x)^(2*D) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (a*K)
  refine ⟨D,Real.exp (a*A+b),Real.exp_pos _, fun x => ?_⟩
  have h₀ : 1 ≤ 1 + dist p x := le_add_of_nonneg_right dist_nonneg
  have h₁ : a*K ≤ ((2*D : ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) D]
  rw [← Real.exp_log (pow_pos (zero_lt_one.trans_le h₀) (2*D)),
    ← Real.exp_add,Real.log_pow,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Real.log_nonneg h₀),
    mul_le_mul_of_nonneg_left (hW x) ha.le]

theorem pole_exponential {k : ℕ} {φ : ℝ → X → ℝ} (hW : Continuous W) (ha : 0 < a)
    (hp : ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∀ x ∈ ball q (4*r), φ r x ≤ a * W x + b + k * Real.log (L * r^2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ ball q (4*r),
      Real.exp (φ r x) ≤ C * r^(2*k) := by
  obtain ⟨L,hL,hp⟩ := hp
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((hW.continuousAt (x := q)).eventually (gt_mem_nhds (lt_add_one _)))
  refine ⟨Real.exp (a*(W q+1)+b) * L^k, by positivity, ?_⟩
  filter_upwards [hp,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < δ/4))] with r hr hr₀ ht
  change 0 < r at hr₀
  change r < δ/4 at ht
  intro x hx
  have h : W x < W q + 1 := hb (ball_subset_ball (by linarith : 4*r ≤ δ) hx)
  rw [mul_assoc,pow_mul,← mul_pow,← Real.exp_log (pow_pos (by positivity : 0 < L*r^2) k),
    ← Real.exp_add,Real.log_pow,Real.exp_le_exp]
  linarith only [hr x hx,mul_le_mul_of_nonneg_left h.le ha.le]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
