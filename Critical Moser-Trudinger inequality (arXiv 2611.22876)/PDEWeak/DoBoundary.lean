import PDEWeak.Extension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compatible lateral data for Do's approximating problems

When the initial complex Hessian is scalar and constant on the sphere,
the compatibility condition fixes one scalar time derivative there.
Cut off the corresponding affine data in a time interval whose length
depends on that derivative. This works even for unbounded slopes.
-/
set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff

namespace PDEWeak

/-- Smooth boundary corrections with prescribed initial slopes, uniformly
small on the whole time interval and eventually zero away from time zero. -/
theorem do_boundary_approx (c : ℕ → ℝ) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (φ j)) ∧
      (∀ j, φ j 0 = 0) ∧ (∀ j, HasDerivAt (φ j) (c j) 0) ∧
      TendstoUniformlyOn φ 0 atTop (Icc 0 (1/2 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, EqOn (φ j) 0 (Ici δ)) := by
  let s (j : ℕ) : ℝ := ((j : ℝ) + 1) * (|c j| + 1)
  let φ (j : ℕ) (t : ℝ) := t * c j * Real.smoothTransition (2 - 2 * (t * s j))
  have hoff (j : ℕ) (t : ℝ) (ht : 1 ≤ t * s j) : φ j t = 0 := by
    unfold φ
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    unfold φ
    fun_prop
  · intro j
    simp [φ]
  · intro j
    apply (show HasDerivAt (fun t : ℝ => t * c j) (c j) 0 by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (c j)).congr_of_eventuallyEq
    have h : ∀ᶠ t : ℝ in 𝓝 0, 1 < 2 - 2 * (t * s j) :=
      (show Continuous (fun t : ℝ => 2 - 2 * (t * s j)) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [h] with t ht
    simp only [φ, Real.smoothTransition.one_of_one_le ht.le, mul_one]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
    intro t ht
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
    rcases le_or_gt 1 (t * s j) with h | h
    · simpa only [hoff j t h, abs_zero] using hε
    have ht0 : 0 ≤ t := ht.1
    apply lt_of_le_of_lt _ hj
    unfold φ
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _))
    rw [abs_mul, abs_of_nonneg ht0, le_div_iff₀ (by positivity)]
    calc
      t * |c j| * (↑j + 1) ≤ t * (|c j| + 1) * (↑j + 1) := by gcongr; linarith
      _ = t * s j := by unfold s; ring
      _ ≤ 1 := h.le
  · intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with j hj
    intro t ht
    have h : 1 < t * (↑j + 1) :=
      (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hj (show δ ≤ t from ht))
    apply hoff
    calc
      1 ≤ t * (↑j + 1) := h.le
      _ ≤ t * (↑j + 1) * (|c j| + 1) :=
        le_mul_of_one_le_right (zero_le_one.trans h.le) (le_add_of_nonneg_left (abs_nonneg _))
      _ = t * s j := mul_assoc _ _ _

end PDEWeak
