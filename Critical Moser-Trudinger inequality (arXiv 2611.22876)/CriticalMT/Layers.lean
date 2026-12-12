import CriticalMT.Counting
import CriticalMT.Summation

/-!
# Recovering the endpoint from two sublevel estimates

The same tail energy is subtracted in the first estimate and charged
in the second.  This dependence is essential at the critical coefficient.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace CriticalMT

noncomputable def height (n k : ℕ) : ℝ := levelRoot n k / levelRoot n n

theorem height_nonneg (n k : ℕ) : 0 ≤ height n k :=
  div_nonneg (levelRoot_nonneg _ _) (levelRoot_nonneg _ _)

theorem height_rpow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    height n k ^ (((n : ℝ)+1)/n) = (k : ℝ)/n := by
  rw [height, Real.div_rpow (levelRoot_nonneg _ _) (levelRoot_nonneg _ _),
    levelRoot_rpow hn, levelRoot_rpow hn]

private theorem scale_exists {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r^(n+1) = (k : ℝ)/n ∧ r * height n k = (k : ℝ)/n := by
  have hpos : 0 < height n k := by unfold height levelRoot; positivity
  have hpow : height n k ^ (n+1) = ((k : ℝ)/n)^n := by
    rw [height, div_pow, levelRoot_pow, levelRoot_pow, div_pow]
  refine ⟨(k : ℝ)/n / height n k, by positivity, ?_, div_mul_cancel₀ _ hpos.ne'⟩
  rw [div_pow, hpow, pow_succ, mul_div_cancel_left₀ _ (by positivity)]

private theorem height_gap {n k l : ℕ} (hn : 0 < n) (hkl : k < l) {r : ℝ}
    (hr : 0 < r) (he : r * height n l = (l : ℝ)/n) :
    ((l : ℝ) - k)/2 ≤ ((n : ℝ)+1)*r*(height n l - height n k) := by
  have hl : 0 < l := Nat.zero_lt_of_lt hkl
  have hlr : 0 < levelRoot n l := by unfold levelRoot; positivity
  have hnr : 0 < levelRoot n n := by unfold levelRoot; positivity
  have hh : height n k ≤ height n l :=
    div_le_div_of_nonneg_right (levelRoot_strictMono hn hkl).le hnr.le
  calc
    _ ≤ _ := levelRoot_gap hn k l hkl
    _ = (n : ℝ)*r*(height n l - height n k) := by
      have he' : (l : ℝ) = n * r * height n l := by
        rw [mul_assoc, he, mul_div_cancel₀ _ (by positivity)]
      unfold height at he' ⊢
      field_simp at he' ⊢
      linear_combination (levelRoot n l - levelRoot n k) * he'
    _ ≤ _ := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hh)]

variable {α : Type*} [MeasurableSpace α]

/-- Two exponential tests, obtained by truncating at the lower level and
taking a double obstacle at that same level. -/
def TwoLevelEstimates (n : ℕ) (H : ℝ) (μ : Measure α) (E : ℕ → Set α) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ T : ℝ, 0 ≤ T ∧
    (∀ r : ℝ, 0 < r → (μ (E k)).toReal ≤
      Real.exp (H + r^(n+1)*(1-T) - ((n:ℝ)+1)*r*height n k)) ∧
    (∀ l : ℕ, k < l → ∀ r : ℝ, 0 < r → (μ (E l)).toReal ≤
      Real.exp (H + r^(n+1)*(1+((n:ℝ)+1)*2^n*T) -
        ((n:ℝ)+1)*r*(2*height n l - height n k)))

private theorem costs {n : ℕ} (hn : 0 < n) {H : ℝ} {μ : Measure α} {E : ℕ → Set α}
    (hh : TwoLevelEstimates n H μ E) {k : ℕ} (hk : 0 < k) :
    ∃ t : ℝ, 0 ≤ t ∧ tailCost μ E k ≤ Real.exp (H - k*t) ∧
      ∀ l : ℕ, k < l → tailCost μ E l ≤
        Real.exp (H + ((n:ℝ)+1)*2^n*t*l - ((l:ℝ)-k)/2) := by
  obtain ⟨T, hT, h₁, h₂⟩ := hh k hk
  refine ⟨T/n, by positivity, ?_, ?_⟩
  · obtain ⟨r, hr, hrp, he⟩ := scale_exists hn hk
    refine (mul_le_mul_of_nonneg_left (h₁ r hr) (Real.exp_pos k).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, hrp, mul_assoc _ r, he]
    field_simp
    linarith
  · intro l hkl
    obtain ⟨r, hr, hrp, he⟩ := scale_exists hn (Nat.zero_lt_of_lt hkl)
    refine (mul_le_mul_of_nonneg_left (h₂ l hkl r hr) (Real.exp_pos l).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, hrp]
    have he' : ((n:ℝ)+1)*r*height n l = (l:ℝ) + (l:ℝ)/n := by
      rw [mul_assoc, he]
      field_simp
    have hm : ((l:ℝ)/n)*(((n:ℝ)+1)*2^n*T) = ((n:ℝ)+1)*2^n*(T/n)*l := by ring
    linarith [height_gap hn hkl hr he]

/-- A dimension-only constant for the power-exponential integral. -/
noncomputable def criticalConstant (n : ℕ) := endpointConstant (countConst n)

theorem endpoint_of_twoLevels {n : ℕ} (hn : 0 < n) {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure α) [IsFiniteMeasure μ] (hm : μ univ ≤ 1)
    (X : α → ℝ≥0∞) (E : ℕ → Set α)
    (hcover : ∀ᵐ x ∂μ, ∀ k : ℕ, (k : ℝ≥0∞) ≤ X x → x ∈ E k)
    (hh : TwoLevelEstimates n H μ E) :
    ∫⁻ x, EReal.exp (X x : EReal) ∂μ ≤
      ENNReal.ofReal (criticalConstant n * Real.exp H) := by
  have hA := Real.one_le_exp_iff.mpr hH
  apply lintegral_exp_le_of_tail_count μ X E hcover (Real.exp H) (countConst n) hA
  · intro k
    by_cases hk : k = 0
    · subst k
      simp only [tailCost, Nat.cast_zero, Real.exp_zero, one_mul]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ _)).trans hm)).trans (by simpa using hA)
    obtain ⟨t, ht, h₁, _⟩ := costs hn hh (Nat.pos_of_ne_zero hk)
    exact h₁.trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
  · intro D hD s hs
    apply card_bound hn hD s
    intro k hk l hl hkl
    by_cases hk0 : k = 0
    · subst k
      refine ⟨1, zero_le_one, by simp, ?_⟩
      have hc : 1 ≤ ((n:ℝ)+1)*2^n := one_le_mul_of_one_le_of_one_le
        (by simp) (one_le_pow₀ (by norm_num))
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) l)]
    obtain ⟨t, ht, h₁, h₂⟩ := costs hn hh (Nat.pos_of_ne_zero hk0)
    have hi := (hs k hk).trans_le h₁
    have hj := (hs l hl).trans_le (h₂ l hkl)
    rw [← Real.exp_add, Real.exp_lt_exp] at hi hj
    exact ⟨t, ht, by linarith, by linarith⟩

end CriticalMT
