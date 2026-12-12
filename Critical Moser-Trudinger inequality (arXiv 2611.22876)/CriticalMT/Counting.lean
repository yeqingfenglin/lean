import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the levels near equality

For the critical power, two levels with deficit at most `D` must either be
near the origin or close to one another.  This is the discrete form of the
one-dimensional estimate used in the endpoint integral.
-/

set_option autoImplicit false

namespace CriticalMT

/-- Inverse of the power `(n+1)/n`, at an integer level. -/
noncomputable def levelRoot (n k : ℕ) : ℝ :=
  (k : ℝ) ^ ((n : ℝ) / (n + 1))

theorem levelRoot_nonneg (n k : ℕ) : 0 ≤ levelRoot n k := by
  unfold levelRoot
  positivity

theorem levelRoot_pow (n k : ℕ) : (levelRoot n k) ^ (n+1) = (k : ℝ) ^ n := by
  unfold levelRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k), Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_natCast]

theorem levelRoot_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (levelRoot n) := by
  intro k l hkl
  have hn' : 0 < n := hn
  exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hkl) (by positivity)

theorem levelRoot_rpow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    levelRoot n k ^ (((n : ℝ) + 1) / n) = (k : ℝ) := by
  have hn' : 0 < n := hn
  unfold levelRoot
  rw [← Real.rpow_mul (Nat.cast_nonneg k),
    show (n : ℝ) / (n + 1) * ((n + 1) / n) = 1 by field_simp, Real.rpow_one]

/-- Lower bound for the increase in inverse power between two levels.
The exponent is at least one half, so the square-root AM–GM bound suffices. -/
theorem levelRoot_gap {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) (hkl : k < l) :
    ((l : ℝ) - k) / 2 ≤ (l : ℝ) / levelRoot n l * (levelRoot n l - levelRoot n k) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.zero_lt_of_lt hkl
  have hpow : 1 / (2 : ℝ) ≤ (n : ℝ) / (n + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [(show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hrat : levelRoot n k / levelRoot n l ≤
      (1 + (k : ℝ) / l) / 2 := by
    unfold levelRoot
    rw [← Real.div_rpow (by positivity) hl.le]
    calc
      _ ≤ ((k : ℝ) / l) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge' (by positivity)
          ((div_le_one hl).mpr (by exact_mod_cast hkl.le)) (by norm_num) hpow
      _ ≤ _ := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) / l) - 1),
          Real.sq_sqrt (show 0 ≤ (k : ℝ) / l by positivity)]
  have hrl : 0 < levelRoot n l := by unfold levelRoot; positivity
  have h := (div_le_iff₀ hrl).mp hrat
  field_simp at h ⊢
  linarith

private def gapFactor (n : ℕ) : ℕ := 4 * (1 + (n+1) * 2^n)

/-- Dimension-dependent counting bound. -/
def countConst (n : ℕ) : ℕ := 2 * gapFactor n + 1

theorem countConst_pos (n : ℕ) : 0 < countConst n := by
  unfold countConst
  omega

private theorem gap_le {n D k l : ℕ} (hD : 1 ≤ D) (hbig : gapFactor n * D ≤ k)
    (hkl : k < l)
    (hp : ∃ T : ℝ, 0 ≤ T ∧ (k : ℝ) * T ≤ D ∧
      ((l : ℝ) - k) / 2 ≤ (D : ℝ) + ((n : ℝ)+1) * 2^n * T * l) :
    l ≤ k + gapFactor n * D := by
  obtain ⟨T, hT, hkT, hcost⟩ := hp
  let c : ℝ := ((n : ℝ)+1) * 2^n
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ (l : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkl.le)
  have hb : 4 * (1 + c) * (D : ℝ) ≤ k := by
    unfold c
    unfold gapFactor at hbig
    exact_mod_cast hbig
  have hk : 0 < (k : ℝ) := by
    have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D from hD)
    exact lt_of_lt_of_le (by positivity) hb
  have hcT : 4 * c * T ≤ 1 := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [hb, mul_le_mul_of_nonneg_left hkT hc, Nat.cast_nonneg (α := ℝ) D]
  change ((l : ℝ) - k) / 2 ≤ D + c * T * l at hcost
  have hl : (l : ℝ) ≤ k + 4 * (1 + c) * D := by
    linarith only [hcost, mul_le_mul_of_nonneg_right hcT hd, mul_le_mul_of_nonneg_left hkT hc]
  unfold c at hl
  unfold gapFactor
  exact_mod_cast hl

/-- Each finite set of levels obeying the two-point energy bound has at
most `countConst n * D` members.  It lies in two intervals of length `Oₙ(D)`. -/
theorem card_bound {n D : ℕ} (_hn : 1 ≤ n) (hD : 1 ≤ D) (s : Finset ℕ)
    (hp : ∀ k ∈ s, ∀ l ∈ s, k < l →
      ∃ T : ℝ, 0 ≤ T ∧ (k : ℝ) * T ≤ D ∧
        ((l : ℝ) - k) / 2 ≤ (D : ℝ) + ((n : ℝ)+1) * 2^n * T * l) :
    s.card ≤ countConst n * D := by
  let J := gapFactor n * D
  let t := s.filter (fun k => J ≤ k)
  have hsize : countConst n * D = 2 * J + D := by
    unfold countConst J
    ring
  rw [hsize]
  by_cases ht : t.Nonempty
  · let k := t.min' ht
    obtain ⟨hks, hbig⟩ := Finset.mem_filter.mp (t.min'_mem ht)
    have hsub : s ⊆ Finset.range J ∪ Finset.Icc k (k + J) := by
      intro l hls
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      by_cases hl : l < J
      · exact Or.inl hl
      have hkl : k ≤ l := t.min'_le l (Finset.mem_filter.mpr ⟨hls, le_of_not_gt hl⟩)
      refine Or.inr ⟨hkl, ?_⟩
      rcases hkl.eq_or_lt with rfl | hlt
      · omega
      exact gap_le hD hbig hlt (hp k hks l hls hlt)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Icc]
    omega
  · have hsub : s ⊆ Finset.range J := by
      intro l hls
      exact Finset.mem_range.mpr (lt_of_not_ge fun h =>
        ht ⟨l, Finset.mem_filter.mpr ⟨hls, h⟩⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega

end CriticalMT
