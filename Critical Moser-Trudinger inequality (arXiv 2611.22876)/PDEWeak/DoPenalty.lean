import PDEWeak.DoContact
import PDEWeak.DoEstimates

/-!
# Contact inequalities from a two-point penalty

At an interior pair, one can vary the first point alone, vary time
backwards, or translate both points by the same vector. The denominator
in the penalty is at least one on the closed cylinder.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000

open Metric Filter Set
open scoped Topology
open PshLines.FirstPass (ComplexModel)

noncomputable section
namespace PDEWeak

/-- Weighted difference with a linear distance penalty. -/
def doPenalty {n : ℕ} (U : ℝ → ComplexModel n → ℝ) (a M L t : ℝ)
    (x y : ComplexModel n) : ℝ :=
  (t-a)^n * (U t y-U t x) / (M^2+2-‖x‖^2-(U t x)^2) - L*‖y-x‖

/-- The three local contacts needed at a maximizing pair. The time
coordinate may be the upper endpoint of the interval. -/
theorem do_penalty_contact {n : ℕ} {U : ℝ → ComplexModel n → ℝ}
    {a M m A L t D : ℝ} {x y : ComplexModel n} (h : DoControl U a M m A)
    (ht : t ∈ Ioc a (1/2:ℝ)) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (he : U t y-U t x = D*(M^2+2-‖x‖^2-(U t x)^2))
    (hmax : ∀ s ∈ Icc a (1/2:ℝ), ∀ z ∈ closedBall (0 : ComplexModel n) 1,
      ∀ w ∈ closedBall (0 : ComplexModel n) 1,
        doPenalty U a M L s z w ≤ doPenalty U a M L t x y) :
    (∀ᶠ z in 𝓝 x, U t y-U t z ≤
      (D + (L/(t-a)^n)*(‖y-z‖ - ‖y-x‖))*(M^2+2-‖z‖^2-(U t z)^2)) ∧
    (∀ᶠ s in 𝓝[<] t, (s-a)^n*(U s y-U s x) ≤ ((t-a)^n*D)*(M^2+2-‖x‖^2-(U s x)^2)) ∧
    (∀ᶠ z in 𝓝 x, U t (z+(y-x))-U t z ≤ D*(M^2+2-‖z‖^2-(U t z)^2)) := by
  have ht' : t ∈ Icc a (1/2:ℝ) := ⟨ht.1.le,ht.2⟩
  have hpow : 0 < (t-a)^n := pow_pos (sub_pos.mpr ht.1) n
  have hwt := zero_lt_one.trans_le (h.weight ht' (ball_subset_closedBall hx))
  have hcontact : doPenalty U a M L t x y = (t-a)^n*D - L*‖y-x‖ := by
    unfold doPenalty
    rw [he, ← mul_assoc, mul_div_cancel_right₀ _ hwt.ne']
  have hbound (s : ℝ) (hs : s ∈ Icc a (1/2:ℝ))
      (z : ComplexModel n) (hz : z ∈ closedBall 0 1)
      (w : ComplexModel n) (hw : w ∈ closedBall 0 1) :
      (s-a)^n*(U s w-U s z) ≤ ((t-a)^n*D + L*(‖w-z‖ - ‖y-x‖))*(M^2+2-‖z‖^2-(U s z)^2) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le (h.weight hs hz))).mp
    have hm := hmax s hs z hz w hw
    rw [hcontact, doPenalty] at hm
    linarith only [hm]
  have hspace (z : ComplexModel n) (hz : z ∈ closedBall 0 1)
      (w : ComplexModel n) (hw : w ∈ closedBall 0 1) :
      U t w-U t z ≤ (D + (L/(t-a)^n)*(‖w-z‖ - ‖y-x‖))*(M^2+2-‖z‖^2-(U t z)^2) := by
    apply le_of_mul_le_mul_left _ hpow
    rw [← mul_assoc, mul_add, ← mul_assoc _ (L/(t-a)^n), mul_div_cancel₀ _ hpow.ne']
    exact hbound t ht' z hz w hw
  refine ⟨?_,?_,?_⟩
  · filter_upwards [closedBall_mem_nhds_of_mem hx] with z hz
    exact hspace z hz y (ball_subset_closedBall hy)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioi.mem_nhds ht.1)] with s hs hs'
    have hst : s ∈ Icc a (1/2:ℝ) :=
      ⟨(show a < s from hs').le, (show s < t from hs).le.trans ht.2⟩
    simpa only [sub_self, mul_zero, add_zero] using
      hbound s hst x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  · have hlim : Tendsto (fun z => z + (y-x)) (𝓝 x) (𝓝 y) := by
      simpa only [show x + (y-x) = y by abel] using
        (show Continuous (fun z => z + (y-x)) by fun_prop).tendsto x
    filter_upwards [closedBall_mem_nhds_of_mem hx,
      hlim (closedBall_mem_nhds_of_mem hy)] with z hz hw
    simpa only [add_sub_cancel_left, sub_self, mul_zero, add_zero] using
      hspace z hz (z + (y-x)) hw

end PDEWeak
