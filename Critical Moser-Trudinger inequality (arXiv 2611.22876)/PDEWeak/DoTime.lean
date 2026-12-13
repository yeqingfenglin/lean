import PDEWeak.DoScaling

/-!
# Positive-time estimates for the approximating flows

Comparison of the two scales (t-a)/(s-a) and 1 bounds a backward
difference quotient. The estimate therefore remains valid at the final
time. A fixed positive delay gives two-sided bounds for the determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak.DoFlow

variable {n : ℕ} {b : ℝ} {U : ℝ → ComplexModel n → ℝ} {a M : ℝ}

/-- Backward difference estimate, including the final time and the closed ball. -/
theorem backward_difference (h : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    (ha : 0 < a) (ha' : a < 1/2) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U t x| ≤ M)
    (hl : ∀ t ∈ Icc a (1/2 : ℝ), EqOn (U t) 0 (sphere (0 : ComplexModel n) 1))
    {s t : ℝ} (hs : a < s) (hst : s ≤ t) (ht : t ≤ 1/2)
    {x : ComplexModel n} (hx : x ∈ closedBall 0 1) :
    (t-a) * |U s x - U t x| ≤ (2*M + n) * (t-s) := by
  have ht' := hs.trans_le hst
  let p := (t-a)/(s-a)
  have hp : 1 ≤ p := (one_le_div (sub_pos.mpr hs)).mpr (sub_le_sub_right hst a)
  have hpt : p * (s-a) = t-a := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  have hps : a + (t-a)/p = s := by
    rw [(show (t-a)/p = s-a from (div_eq_iff (zero_lt_one.trans_le hp).ne').mpr
      (by rw [mul_comm,hpt]))]
    ring
  have hu' := hu a ⟨le_rfl,ha'.le⟩
  have H := h.scaling_bound hn hb ha ha' hM hu' hl hp le_rfl
    (r := t-a) ⟨sub_nonneg.mpr ht'.le,sub_le_sub_right ht a⟩ hx
  rw [hps, div_one, add_sub_cancel, one_mul, abs_of_nonneg (sub_nonneg.mpr hp)] at H
  have hmul : p * |U s x - U t x| ≤ (2*M+n) * (p-1) := by
    calc
      _ = |(p * U s x - U t x) - (p-1) * U t x| := by
        rw [show p * U s x - U t x - (p-1) * U t x = p * (U s x - U t x) by ring,
          abs_mul, abs_of_nonneg (zero_le_one.trans hp)]
      _ ≤ |p * U s x - U t x| + |(p-1) * U t x| := abs_sub _ _
      _ ≤ (M+n)*(p-1) + (p-1)*M := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp)]
        exact add_le_add H (mul_le_mul_of_nonneg_left (hu t ⟨ht'.le,ht⟩ x hx) (sub_nonneg.mpr hp))
      _ = _ := by ring
  have hdiff : (p-1)*(s-a) = t-s := by rw [sub_mul,hpt]; ring
  calc
    _ = p * |U s x - U t x| * (s-a) := by rw [← hpt]; ring
    _ ≤ (2*M+n) * (p-1) * (s-a) := mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hs.le)
    _ = _ := by rw [mul_assoc,hdiff]

/-- A time derivative bound independent of all initial derivatives. -/
theorem time_bound (h : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    (ha : 0 < a) (ha' : a < 1/2) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U t x| ≤ M)
    (hl : ∀ t ∈ Icc a (1/2 : ℝ), EqOn (U t) 0 (sphere (0 : ComplexModel n) 1)) :
    ∀ t ∈ Ioc a (1/2 : ℝ), ∀ x ∈ ball (0 : ComplexModel n) 1,
      (t-a) * |deriv (fun s => U s x) t| ≤ 2*M + (n : ℝ) := by
  intro t ht x hx
  obtain ⟨d,hd,_⟩ := (h.equation t ⟨ha.trans ht.1,ht.2⟩ x hx).2
  rw [hd.deriv]
  apply le_of_tendsto ((tendsto_const_nhds (x := t-a)).mul
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.abs)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioi.mem_nhds ht.1)] with s hst hs
  have hst' : s < t := hst
  rw [slope_def_field,abs_div,abs_of_neg (sub_neg.mpr hst'),neg_sub,
    ← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hst')]
  exact h.backward_difference hn hb ha ha' hM hu hl hs hst'.le ht.2 (ball_subset_closedBall hx)

/-- On each delayed time interval the complex determinant stays in a
compact subinterval of the positive reals. -/
theorem determinant_bounds (h : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    (ha : 0 < a) (ha' : a < 1/2) (hM : 0 ≤ M)
    (hu : ∀ t ∈ Icc a (1/2 : ℝ), ∀ x ∈ closedBall (0 : ComplexModel n) 1, |U t x| ≤ M)
    (hl : ∀ t ∈ Icc a (1/2 : ℝ), EqOn (U t) 0 (sphere (0 : ComplexModel n) 1))
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (a+δ) (1/2 : ℝ))
    {x : ComplexModel n} (hx : x ∈ ball 0 1) :
    (complexHessian (U t) x).det.re ∈
      Icc ((1/2 : ℝ)^n * b * Real.exp (-((2*M+n)/δ))) (b * Real.exp ((2*M+n)/δ)) := by
  have hat := (lt_add_of_pos_right a hδ).trans_le ht.1
  obtain ⟨d,hd,he⟩ := (h.equation t ⟨ha.trans hat,ht.2⟩ x hx).2
  have htime := h.time_bound hn hb ha ha' hM hu hl t ⟨hat,ht.2⟩ x hx
  rw [hd.deriv] at htime
  have hd' : |d| ≤ (2*M+n)/δ := by
    rw [le_div_iff₀' hδ]
    exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : δ ≤ t-a) (abs_nonneg d)).trans htime
  have ht' : 1/2 ≤ 1-t := by linarith [ht.2]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht' n
  have h₂ : (1-t)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [he]
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_right h₁ hb.le)
      (Real.exp_le_exp.mpr (abs_le.mp hd').1) (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (by linarith) _) hb.le),
    mul_le_mul (mul_le_of_le_one_left hb.le h₂)
      (Real.exp_le_exp.mpr (abs_le.mp hd').2) (Real.exp_pos _).le hb.le⟩

end PDEWeak.DoFlow
