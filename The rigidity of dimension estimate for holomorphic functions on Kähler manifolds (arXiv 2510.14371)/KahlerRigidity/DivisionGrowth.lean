import KahlerRigidity.Growth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial growth from a logarithmic division estimate
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Real
namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {X : Type*} [MetricSpace X] {a b : ℕ} {f g h : X → ℂ} {p : X}

lemma square_bound {d : ℕ} (h : HasGrowth p d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z, dist p z ≤ 4*r → ‖f z‖^2 ≤ C * r^(2*d) := by
  obtain ⟨B,hB,hf⟩ := h
  refine ⟨(B * 5^d)^2,sq_nonneg _,fun r hr z hz => ?_⟩
  have he : ‖f z‖ ≤ B * 5^d * r^d := by
    rw [mul_assoc,← mul_pow]
    exact (hf z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hB)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by rw [mul_pow,← pow_mul,mul_comm d])

theorem growth_of_log_bound (hf : HasGrowth p a f) (hg : HasGrowth p b g)
    {A c : ℝ} (hc : 0 < c)
    (hupper : ∀ y : X, ∀ r : ℝ, 1 ≤ r → dist p y ≤ r → ∀ B : ℝ, 1 ≤ B →
      (∀ z, dist p z ≤ 4*r → 1 + 2*‖g z‖^2 + ‖f z‖^2 ≤ B) →
      log (2+‖h y‖^2) ≤ A * (log B - log c)) :
    ∃ k : ℕ, HasGrowth p k h := by
  obtain ⟨C,hC,hf'⟩ := square_bound hf
  obtain ⟨L,hL,hg'⟩ := square_bound hg
  let M := 1 + 2*L + C + c
  let d := 2 * (a+b)
  have hM : 1 ≤ M := by unfold M; linarith
  have hMc : c ≤ M := by unfold M; linarith
  obtain ⟨k,hk⟩ := exists_nat_ge A
  refine ⟨d*k,(M/c)^k,by have := zero_lt_one.trans_le hM; positivity,fun y => ?_⟩
  let r := 1 + dist p y
  have hr : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' := one_le_pow₀ hr (n := d)
  have hB : 1 ≤ M * r^d := one_le_mul_of_one_le_of_one_le hM hr'
  have hB' : c ≤ M * r^d := hMc.trans (le_mul_of_one_le_right
    (zero_le_one.trans hM) hr')
  have hu : log (2+‖h y‖^2) ≤ A * (log (M*r^d) - log c) := by
    apply hupper y r hr (by unfold r; linarith) (M*r^d) hB
    intro z hz
    have hf'' := (hf' r hr z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by unfold d; omega : 2*a ≤ d)) hC)
    have hg'' := (hg' r hr z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by unfold d; omega : 2*b ≤ d)) hL)
    unfold M
    linarith only [hf'',hg'',hr',mul_nonneg hc.le (zero_le_one.trans hr')]
  have ht := hu.trans (mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (log_le_log hc hB')))
  rw [← log_div (hc.trans_le hB').ne' hc.ne',← log_pow] at ht
  have hpos : 0 < M*r^d/c := div_pos (hc.trans_le hB') hc
  have hs := (log_le_log_iff (by positivity) (pow_pos hpos k)).mp ht
  rw [mul_div_right_comm,mul_pow,← pow_mul] at hs
  exact (show ‖h y‖ ≤ 2+‖h y‖^2 by nlinarith [sq_nonneg (‖h y‖-1)]).trans hs

end KahlerRigidity.Liu.ParallelComplexStructure.Division
