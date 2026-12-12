import CriticalMT.Layers
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Measure-theoretic tests for the power-exponential functional -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace CriticalMT

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

/-- Exponential Chebyshev estimate in a form adapted to a bounded test potential. -/
theorem volume_test (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    {f : α → ℝ≥0∞} {a L : ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (Real.exp a) ≤ f x)
    (hf : (∫⁻ x, f x ∂μ) < ⊤) (hp : 1 ≤ ∫⁻ x, f x ∂μ)
    (hl : Real.log (∫⁻ x, f x ∂μ).toReal ≤ L) :
    (μ s).toReal ≤ Real.exp (L - a) := by
  have hle : ENNReal.ofReal (Real.exp a) * μ s ≤ ∫⁻ x, f x ∂μ := by
    rw [← setLIntegral_const]
    apply le_trans _ (setLIntegral_le_lintegral s f)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hs] with x hx hxs
    exact hx hxs
  have h' := ENNReal.toReal_mono hf.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos a).le] at h'
  have hpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hf.ne
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h'.trans ((Real.log_le_iff_le_exp hpos).mp hl)

theorem tail_split (μ : Measure α) {u : α → ℝ}
    (hm : AEMeasurable u μ) (hneg : ∀ᵐ x ∂μ, u x ≤ 0) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ x, ENNReal.ofReal (-max (u x) (-s)) ∂μ) +
      (∫⁻ x, ENNReal.ofReal (-u x - s) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (-u x) ∂μ := by
  have hmf : AEMeasurable (fun x => ENNReal.ofReal (-max (u x) (-s))) μ :=
    (hm.max (aemeasurable_const (b := -s))).neg.ennreal_ofReal
  rw [← lintegral_add_left' hmf]
  apply lintegral_congr_ae
  filter_upwards [hneg] with x hx
  by_cases h : u x ≤ -s
  · rw [max_eq_right h, neg_neg, ← ENNReal.ofReal_add hs (by linarith : 0 ≤ -u x - s)]
    ring_nf
  · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_of_nonpos (by linarith : -u x - s ≤ 0),
      add_zero]

theorem test_energy {E G T : ℝ≥0∞} (hE : E ≤ 1)
    (hG : G ≤ E + ENNReal.ofReal ((n:ℝ)+1) * (ENNReal.ofReal ((2:ℝ)^n) * T))
    (hT : T ≠ ⊤) : G.toReal ≤ 1 + ((n:ℝ)+1)*2^n*T.toReal := by
  have hle := hG.trans (add_le_add hE le_rfl)
  have hfin : (1 : ℝ≥0∞) + ENNReal.ofReal ((n:ℝ)+1) * (ENNReal.ofReal ((2:ℝ)^n) * T) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT)⟩
  have h := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.mp hfin).2, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at h
  exact h

theorem first_test_energy {F T : ℝ≥0∞} (h : F + T ≤ 1) :
    T ≠ ⊤ ∧ F.toReal ≤ 1 - T.toReal := by
  have hf := ENNReal.add_ne_top.mp (ne_of_lt (lt_of_le_of_lt h ENNReal.one_lt_top))
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_add hf.1 hf.2, ENNReal.toReal_one] at hr
  exact ⟨hf.2, by linarith⟩

theorem test_scale {r E M : ℝ} (hr : 0 < r) (hE : E ≤ M) :
    (((n:ℝ)+1)^(n+1))⁻¹ * ((((n:ℝ)+1)*r)^(n+1) * E) ≤ r^(n+1)*M := by
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

/-- Passage from the discrete layer estimate to a real nonpositive potential. -/
theorem endpoint_of_sublevels (hn : 0 < n) {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure α) [IsFiniteMeasure μ] (hm : μ univ ≤ 1)
    (u : α → ℝ) (hu : ∀ᵐ x ∂μ, u x ≤ 0)
    (ht : TwoLevelEstimates n H μ (fun k => {x | height n k ≤ -u x})) :
    (∫⁻ x, EReal.exp (((n : ℝ) : EReal) *
      ((((-(u x : EReal)).toENNReal ^ (((n:ℝ)+1)/n)) : ℝ≥0∞) : EReal)) ∂μ) ≤
      ENNReal.ofReal (criticalConstant n * Real.exp H) := by
  let q := ((n:ℝ)+1)/n
  let X (x : α) := ENNReal.ofReal ((n:ℝ)*(-u x)^q)
  have hq : 0 < q := by unfold q; positivity
  have he (x : α) (hx : u x ≤ 0) :
      ((n:ℝ) : EReal) * ((((-(u x : EReal)).toENNReal ^ q) : ℝ≥0∞) : EReal) = (X x : EReal) := by
    have hx' := neg_nonneg.mpr hx
    have hp := Real.rpow_nonneg hx' q
    unfold X
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_nonneg hx' hq.le,
      EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast hp), ← EReal.coe_mul,
      EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast (mul_nonneg (Nat.cast_nonneg n) hp))]
  refine le_trans (lintegral_mono_ae ?_) (endpoint_of_twoLevels hn hH μ hm X _ ?_ ht)
  · filter_upwards [hu] with x hx
    exact le_of_eq (congrArg EReal.exp (he x hx))
  · filter_upwards [hu] with x hx
    intro k hk
    have hr := ENNReal.toReal_mono (show X x ≠ ⊤ from ENNReal.ofReal_ne_top) hk
    have hx' := neg_nonneg.mpr hx
    unfold X at hr
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx' q))] at hr
    change height n k ≤ -u x
    by_contra! hlt
    have h := Real.rpow_lt_rpow hx' hlt hq
    rw [show height n k ^ q = _ from height_rpow hn k, lt_div_iff₀ (by positivity : (0:ℝ)<n)] at h
    linarith

end CriticalMT
