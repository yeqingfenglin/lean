import KahlerRigidity.GrowthRealGap

/-!
# Outward propagation of a gap and bounds at the outer radius

The three-circle inequality propagates a single strict separation of
exponents to every larger ratio of radii. The projection on the lower
growth space is then bounded uniformly in the outer ball norm.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α : ℝ}


theorem outward_ratio (ht : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    {r R T b : ℝ} (hr : 0 < r) (hT : 1 < T) (hr' : r*T ≤ R)
    (h : T^b * maxModulus p f r ≤ maxModulus p f (r*T)) :
    maxModulus p f r ≤ (r/R)^b * maxModulus p f R := by
  have hT₀ := zero_lt_one.trans hT
  have hs := lt_mul_of_one_lt_right hr hT
  have hrR := hs.trans_le hr'
  have hR := hr.trans hrR
  by_cases hn : f = 0
  · rw [hn,modulus_zero p hr,modulus_zero p hR,mul_zero]
  have hm := maxModulus_pos ht hf hc hn hr
  have hM := maxModulus_pos ht hf hc hn hR
  have h₁ := log_le_log (mul_pos (rpow_pos_of_pos hT₀ _) hm) h
  rw [log_mul (rpow_pos_of_pos hT₀ _).ne' hm.ne',log_rpow hT₀] at h₁
  have h₂ := log_maxModulus ht hf hc hn hr hs.le hr' hrR
  have h₃ := (le_div_iff₀ (sub_pos.mpr (log_lt_log hr hrR))).mp (h₁.trans h₂)
  rw [log_mul hr.ne' hT₀.ne'] at h₃
  have hx := div_pos hr hR
  rw [← log_le_log_iff hm (mul_pos (rpow_pos_of_pos hx b) hM),
    log_mul (rpow_pos_of_pos hx b).ne' hM.ne',log_rpow hx,log_div hr.ne' hR.ne']
  apply le_of_mul_le_mul_left _ (log_pos hT)
  linarith only [h₃]

theorem residue_outer (ht : ThreeCircle p A) (hc : ∀ f ∈ A, Continuous f)
    (ha : 0 ≤ α) (hf : f ∈ A) {g : X → ℂ} (hg : g ∈ realGrowth A p α)
    {T δ R : ℝ} (hT : 1 < T) (hδ : 2 ≤ T^δ) (hR : T ≤ R)
    (h : T^(α+δ) * maxModulus p (f-g) (R/T) ≤ maxModulus p (f-g) R) :
    maxModulus p (f-g) R ≤ 2 * (1+T^α) * maxModulus p f R := by
  have ht₀ := zero_lt_one.trans hT
  have hR₀ := ht₀.trans_le hR
  have hr := div_pos hR₀ ht₀
  have hd := (hc f hf).sub (hc g hg.1)
  have h₁ := modulus_sub_le p (hc f hf) (hc g hg.1) hR₀
  have h₂ := realGrowth_ratio ht hc ha hg hr hT.le
  rw [mul_div_cancel₀ _ ht₀.ne'] at h₂
  have h₃ := modulus_sub_le p (hc f hf) (g := f-g) hd hr
  rw [sub_sub_cancel] at h₃
  have h₄ := modulus_mono p (hc f hf) hr (div_le_self hR₀.le hT.le)
  have hz := modulus_nonneg p (f := f-g) hd hr
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₄ _))
    (rpow_pos_of_pos ht₀ α).le
  have h₆ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (rpow_pos_of_pos ht₀ α).le) hz
  rw [rpow_add ht₀] at h
  linarith only [h₁,h₂,h₅,h₆,h]

end KahlerRigidity.Liu.GrowthApproximation
