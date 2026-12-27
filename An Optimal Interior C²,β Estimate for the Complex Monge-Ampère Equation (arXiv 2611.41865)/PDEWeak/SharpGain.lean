import PDEWeak.GreenGradient

/-!
# The one-step Hölder gain in Section 3

The contact estimate gives the Green error with exponent
`2 - (1 - β/2) * (1 - α)`. Before using Appendix A, subtract the affine
Taylor polynomial at the centre. This preserves the error and keeps the
new gradient seminorm independent of the size of the affine part.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA

private theorem green_affine_fixed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : E →L[ℝ] ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    green (fun y => D y + b) t x = D x + b := by
  let A (y : E) := D y + b
  have hA : Continuous A := D.continuous.add continuous_const
  have h (s : ℝ) : ballMean A s x = A x := by
    have he (y : E) : A (x + s • y) = A x + D (s • y) := by
      unfold A
      rw [map_add, add_right_comm]
    have hi : IntegrableOn (fun _ : E => A x) (closedBall (0:E) 1) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hj : IntegrableOn (fun y => D (s • y)) (closedBall (0:E) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
    have hc := setAverage_const (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne (A x)
    rw [setAverage_eq] at hc
    unfold ballMean
    simp_rw [he]
    rw [setAverage_eq, integral_add hi hj, ball_linear_zero, add_zero]
    exact hc
  have hi := radial_integrable hA x t
  exact le_antisymm (green_upper ht hi (fun s _ => (h s).le))
    (green_lower ht hi (fun s _ => (h s).ge))

variable {n : ℕ} {α β K L m : ℝ} (o : ComplexModel n)

/-- One application of the gradient estimate of Appendix A multiplies the
remaining gap to exponent one by exactly `1 - β/2`. -/
theorem sharp_gradient_gain (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    let a := 1-(1-β/2)*(1-α)
    α < a ∧ a < 1 ∧ ∃ D : ℝ, 0 < D ∧ ∀ u g : ComplexModel n → ℝ, GreenLaws o u g →
      GradientBound u (ball o 2) α K →
      Continuous g → (∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      GradientBound u (closedBall o (1/8)) a D := by
  intro a
  have hα₀ := alpha_positive hn hα
  have ha : α < a := by unfold a; nlinarith [mul_pos hβ (sub_pos.mpr hα1)]
  have ha1 : a < 1 := sub_lt_self _ (mul_pos (by linarith) (sub_pos.mpr hα1))
  obtain ⟨C,hC,herr⟩ := holder_green_error o hn hα hα1.le hβ hβ1 hK hm hL M
  obtain ⟨H,hH,hgain⟩ := PDEWeak.GreenGradient.green_gradient
    (o := o) (r := 1/4) (R := 1/2) (t₀ := 1/2)
    (hα₀.trans ha) ha1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ha,ha1,H*(K+C),by positivity,?_⟩
  intro u g laws grad hg hval hf
  have hu := laws.continuous
  have he := herr u g laws grad hg hval hf
  let D := fderiv ℝ u o
  let b := u o - D o
  let A (y : ComplexModel n) := D y + b
  have hA : Continuous A := D.continuous.add continuous_const
  have hsub : ball o (1/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have hnorm (y) (hy : y ∈ ball o (1/2)) : ‖fderiv ℝ u y - D‖ ≤ K := by
    apply (grad.holder o (mem_ball_self (by norm_num)) y (hsub hy)).trans
    exact mul_le_of_le_one_right hK.le (Real.rpow_le_one dist_nonneg
      ((mem_ball.mp hy).le.trans (by norm_num)) hα₀.le)
  have hb (x) (hx : x ∈ ball o (1/2)) : |(u - A) x| ≤ K := by
    have ht := (convex_ball o (1/2)).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => grad.diff y (hsub hy)) hnorm (mem_ball_self (by norm_num)) hx
    have hi : ‖x-o‖ ≤ 1 := by rw [← dist_eq_norm]; linarith [mem_ball.mp hx]
    rw [Pi.sub_apply, show u x - A x = u x - u o - D (x-o) by
      unfold A b; rw [map_sub]; ring, ← Real.norm_eq_abs]
    exact ht.trans (mul_le_of_le_one_right hK.le hi)
  have hq (x) (hx : x ∈ ball o (1/2)) (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :
      |green (u-A) t x - (u-A) x| ≤ C*t^(1+a) := by
    have hlin := Regularity.G_sub hu hA t
    rw [Regularity.G_real (hu.sub hA) ht.le, Regularity.G_real hu ht.le,
      Regularity.G_real hA ht.le] at hlin
    have haff : green A t x = A x := green_affine_fixed D b ht x
    obtain ⟨hl,hh⟩ := he t ht ht'.le x (ball_subset_closedBall hx)
    rw [hlin, Pi.sub_apply, Pi.sub_apply, haff, sub_sub_sub_cancel_right, abs_of_nonneg hl,
      show 1+a = 2-(1-β/2)*(1-α) by unfold a; ring]
    exact hh
  have hv := (hgain (u-A) K C hK.le hC.le (hu.sub hA) hb hq).1
  have hi : closedBall o (1/8) ⊆ ball o (1/4) := closedBall_subset_ball (by norm_num)
  have hj : closedBall o (1/8) ⊆ ball o 2 := closedBall_subset_ball (by norm_num)
  have hd (x) (hx : x ∈ closedBall o (1/8)) :
      fderiv ℝ (u-A) x = fderiv ℝ u x - D :=
    ((grad.diff x (hj hx)).hasFDerivAt.sub (D.hasFDerivAt.add_const b)).fderiv
  refine ⟨fun x hx => grad.diff x (hj hx), ?_⟩
  intro x hx y hy
  have h := hv.holder x (hi hx) y (hi hy)
  rwa [hd y hy, hd x hx, sub_sub_sub_cancel_right] at h

end InteriorCMA
