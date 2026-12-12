import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a bound on the number of near-extremal levels to the critical integral

If the cost of each level is at most `A` and at most `C * D` levels cost
more than `A * exp (-D)`, summing over the integer deficits costs at most
`A * C / (1 - exp (-1))²`. A second decomposition into unit intervals
controls the critical integral, including at points where the exponent is infinite.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Classical

namespace CriticalMT

noncomputable def endpointConstant (C : ℕ) : ℝ :=
  1 + Real.exp 1 * C * (1 / (1 - Real.exp (-1)) ^ 2)

theorem endpointConstant_one_le (C : ℕ) : 1 ≤ endpointConstant C := by
  unfold endpointConstant
  exact le_add_of_nonneg_right (by positivity)

theorem endpointConstant_pos (C : ℕ) : 0 < endpointConstant C :=
  lt_of_lt_of_le zero_lt_one (endpointConstant_one_le C)

private theorem sum_deficits :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-(j : ℝ)))
      (1 / (1 - Real.exp (-1)) ^ 2) := by
  have hr : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul,
    mul_neg, mul_one] using hasSum_choose_mul_geometric_of_norm_lt_one 1 hr

private theorem layer_cost {A t : ℝ} (hA : 0 < A) (htA : t ≤ A) :
    ENNReal.ofReal t ≤ ∑' j : ℕ,
      if A * Real.exp (-((j + 1 : ℕ) : ℝ)) < t then
        ENNReal.ofReal (A * Real.exp (-(j : ℝ))) else 0 := by
  by_cases ht : 0 < t
  · let r := Real.log (A / t)
    have hr : 0 ≤ r := Real.log_nonneg ((one_le_div ht).mpr htA)
    have he : A * Real.exp (-r) = t := by
      rw [Real.exp_neg, Real.exp_log (div_pos hA ht), inv_div, ← mul_div_assoc,
        mul_comm A t, mul_div_cancel_right₀ _ hA.ne']
    have hlt : A * Real.exp (-((⌊r⌋₊ + 1 : ℕ) : ℝ)) < t := by
      rw [← he]
      apply mul_lt_mul_of_pos_left _ hA
      rw [Real.exp_lt_exp, neg_lt_neg_iff, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one r
    refine le_trans ?_ (ENNReal.le_tsum ⌊r⌋₊)
    rw [if_pos hlt]
    apply ENNReal.ofReal_le_ofReal
    rw [← he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (Nat.floor_le hr))) hA.le
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt ht)]
    exact zero_le

/-- A discrete distribution estimate, with finite test sets so a separate
finiteness proof for the sets of near-extremal levels is unnecessary. -/
theorem tsum_le_of_cost_count (w : ℕ → ℝ) (A : ℝ) (C : ℕ) (hA : 0 < A)
    (hmax : ∀ k, w k ≤ A)
    (hcount : ∀ D : ℕ, 0 < D → ∀ s : Finset ℕ,
      (∀ k ∈ s, A * Real.exp (-(D : ℝ)) < w k) → s.card ≤ C * D) :
    ∑' k, ENNReal.ofReal (w k) ≤
      ENNReal.ofReal (C * A * (1 / (1 - Real.exp (-1)) ^ 2)) := by
  refine (ENNReal.tsum_le_tsum (fun k => layer_cost hA (hmax k))).trans ?_
  rw [ENNReal.tsum_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ (C : ℝ) * A),
    ← sum_deficits.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      sum_deficits.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let p (k : ℕ) := A * Real.exp (-((j + 1 : ℕ) : ℝ)) < w k
  have hcard := hcount (j+1) (Nat.succ_pos j) (s.filter p)
    (fun k hk => (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_filter p, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((C * (j+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (A * Real.exp (-(j : ℝ))) :=
      mul_le_mul_left (Nat.cast_le.mpr hcard) _
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      ring

variable {α : Type*} [MeasurableSpace α]

/-- Exponentially weighted mass of a superlevel set. -/
noncomputable def tailCost (μ : Measure α) (E : ℕ → Set α) (k : ℕ) : ℝ :=
  Real.exp k * (μ (E k)).toReal

private theorem exp_le_of_levels (a : ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (h : ∀ k : ℕ, (k : ℝ≥0∞) ≤ a → ENNReal.ofReal (Real.exp ((k : ℝ) + 1)) ≤ b k) :
    EReal.exp (a : EReal) ≤ ∑' k, b k := by
  by_cases ha : a = ∞
  · have htop : ∑' k, b k = ∞ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
      refine le_trans ?_ ((h k (by rw [ha]; exact le_top)).trans (ENNReal.le_tsum k))
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ((k : ℝ) + 1)])
    rw [htop]
    exact le_top
  · have hk : (⌊a.toReal⌋₊ : ℝ≥0∞) ≤ a := by
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal ha] using
        ENNReal.ofReal_le_ofReal (Nat.floor_le (ENNReal.toReal_nonneg (a := a)))
    refine le_trans ?_ ((h _ hk).trans (ENNReal.le_tsum _))
    rw [← EReal.coe_ennreal_toReal ha, EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.lt_floor_add_one _).le)

/-- The integer levels may be any sets covering the corresponding tails almost
everywhere. Passing to measurable hulls preserves all the costs. -/
theorem lintegral_exp_le_of_tail_count (μ : Measure α) [IsFiniteMeasure μ]
    (X : α → ℝ≥0∞) (E : ℕ → Set α)
    (hcover : ∀ᵐ x ∂μ, ∀ k : ℕ, (k : ℝ≥0∞) ≤ X x → x ∈ E k)
    (A : ℝ) (C : ℕ) (hA : 1 ≤ A)
    (hmax : ∀ k, tailCost μ E k ≤ A)
    (hcount : ∀ D : ℕ, 0 < D → ∀ s : Finset ℕ,
      (∀ k ∈ s, A * Real.exp (-(D : ℝ)) < tailCost μ E k) → s.card ≤ C * D) :
    ∫⁻ x, EReal.exp (X x : EReal) ∂μ ≤ ENNReal.ofReal (endpointConstant C * A) := by
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let g (k : ℕ) := (toMeasurable μ (E k)).indicator
    (fun _ => ENNReal.ofReal (Real.exp ((k : ℝ) + 1)))
  have hg (k : ℕ) : AEMeasurable (g k) μ :=
    (measurable_const.indicator (measurableSet_toMeasurable μ (E k))).aemeasurable
  have hgint (k : ℕ) : ∫⁻ x, g k x ∂μ =
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (tailCost μ E k) := by
    unfold g tailCost
    rw [lintegral_indicator_const (measurableSet_toMeasurable μ (E k)),
      measure_toMeasurable, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm (ENNReal.ofReal (Real.exp k)) (ENNReal.ofReal (Real.exp 1)), mul_assoc]
  calc
    _ ≤ ∫⁻ x, ∑' k, g k x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with x hx
      refine exp_le_of_levels (X x) (fun k => g k x) fun k hk => ?_
      simp only [g, Set.indicator_of_mem (subset_toMeasurable μ (E k) (hx k hk)), le_refl]
    _ = ENNReal.ofReal (Real.exp 1) * ∑' k, ENNReal.ofReal (tailCost μ E k) := by
      rw [lintegral_tsum hg]
      simp only [hgint, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (C * A * (1 / (1 - Real.exp (-1)) ^ 2)) :=
      mul_le_mul_right (tsum_le_of_cost_count _ _ _ hA' hmax hcount) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      unfold endpointConstant
      linarith

end CriticalMT
