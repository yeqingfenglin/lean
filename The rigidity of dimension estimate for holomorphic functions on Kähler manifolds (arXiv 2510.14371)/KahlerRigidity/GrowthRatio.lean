import KahlerRigidity.LiuMaximumModulus
import KahlerRigidity.CheegerColding.FiniteGrowth

/-!
# Inward propagation of a growth ratio

A bound on the ratio at one outer annulus controls all smaller
scales down to the normalizing radius. The exponent may be real.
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
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}

theorem modulus_smul (p : X) (hc : Continuous f) {r : ℝ} (hr : 0 < r)
    (a : ℂ) : maxModulus p (a • f) r = ‖a‖ * maxModulus p f r := by
  obtain ⟨⟨x,hx,he⟩,hb⟩ := maxModulus_spec p hc hr
  obtain ⟨⟨y,hy,he'⟩,hb'⟩ := maxModulus_spec p (f := a • f) (continuous_const.smul hc) hr
  apply le_antisymm
  · rw [he',Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _ hy) (norm_nonneg _)
  · rw [he,← norm_smul]
    exact hb' _ hx

theorem modulus_nonneg (p : X) (hc : Continuous f) {r : ℝ} (hr : 0 < r) :
    0 ≤ maxModulus p f r :=
  (norm_nonneg _).trans ((maxModulus_spec p hc hr).2 p (by simpa using hr.le))

theorem inward_ratio (ht : ThreeCircle p A) (hf : f ∈ A) (hc : Continuous f)
    (hn : f ≠ 0) (h₁ : maxModulus p f 1 = 1)
    {R T b : ℝ} (hR : 1 ≤ R) (hT : 1 < T)
    (h : maxModulus p f (R*T) ≤ T^b * maxModulus p f R)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ R*T) :
    maxModulus p f s ≤ s^b := by
  have hR₀ := zero_lt_one.trans_le hR
  have hT₀ := zero_lt_one.trans hT
  have hRT := hR.trans_lt (lt_mul_of_one_lt_right hR₀ hT)
  have h₀ := log_pos hRT
  have hsec (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ R*T) :
      log (maxModulus p f x) * log (R*T) ≤ log x * log (maxModulus p f (R*T)) := by
    have hj := log_maxModulus ht hf hc hn zero_lt_one hx hx' hRT
    rw [log_one,h₁,log_one,mul_zero,zero_add,sub_zero,sub_zero] at hj
    exact (le_div_iff₀ h₀).mp hj
  have hz := maxModulus_pos ht hf hc hn (zero_lt_one.trans hRT)
  have hlog := log_le_log hz h
  rw [log_mul (rpow_pos_of_pos hT₀ _).ne' (maxModulus_pos ht hf hc hn hR₀).ne',
    log_rpow hT₀] at hlog
  have hupper : log (maxModulus p f (R*T)) ≤ b * log (R*T) := by
    apply le_of_mul_le_mul_left _ (log_pos hT)
    have hle := hsec R hR (le_mul_of_one_le_right hR₀.le hT.le)
    have hle' := mul_le_mul_of_nonneg_right hlog h₀.le
    rw [log_mul hR₀.ne' hT₀.ne'] at hle hle' ⊢
    linarith only [hle,hle']
  have hs₀ := zero_lt_one.trans_le hs
  rw [← log_le_log_iff (maxModulus_pos ht hf hc hn hs₀)
    (rpow_pos_of_pos hs₀ b), log_rpow hs₀]
  apply le_of_mul_le_mul_right _ h₀
  exact ((hsec s hs hs').trans (mul_le_mul_of_nonneg_left hupper (log_nonneg hs))).trans_eq
    (by ring)

omit [MetricSpace X] [ProperSpace X] in
theorem outer_scale (d : ℕ) (C L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 1 < T ∧ L < T ∧ C * T^d ≤ T^((d:ℝ)+δ) := by
  obtain ⟨T,hT,hL,h⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((eventually_gt_atTop L).and ((tendsto_rpow_atTop hδ).eventually
      (eventually_ge_atTop C)))).exists
  have h₀ := zero_lt_one.trans hT
  refine ⟨T,hT,hL,?_⟩
  rw [rpow_add h₀,rpow_natCast,mul_comm C]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end KahlerRigidity.Liu.GrowthApproximation
