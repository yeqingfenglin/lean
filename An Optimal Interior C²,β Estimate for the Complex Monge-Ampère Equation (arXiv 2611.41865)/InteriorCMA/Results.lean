import InteriorCMA.Interpolation

/-!
# Uniform estimates for the integral (2.1)

These statements use concrete functions and the actual root density g.
All bounds are chosen before the solution and the density. See GreenLaws
for the analytic prerequisites and RealSmoothing for the real derivative
estimate from the proof of (2.5).
-/
set_option autoImplicit false
open Metric Set MeasureTheory
open PshLines.FirstPass (ComplexModel)

namespace InteriorCMA

variable {n : ℕ} {α β K L m M : ℝ} (o : ComplexModel n)

/-- A uniform error bound with the requested exponent. -/
def GreenBound (o : ComplexModel n) (u : ComplexModel n → ℝ) (a C : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o (1/2),
    0 ≤ green u t z - u z ∧ green u t z - u z ≤ C*t^a

theorem GradientBound.enlarge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {S : Set E} {K' : ℝ} (h : GradientBound u S α K) (hle : K ≤ K') :
    GradientBound u S α K' :=
  ⟨h.diff, fun x hx y hy => (h.holder x hx y hy).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))⟩

theorem alpha_positive (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) : 0 < α := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 2/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)
  linarith

/-- The two cases of the averaging estimate, before specifying the
regularity assumption on the density. -/
theorem green_error (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : (0 < β ∧ β < 1) ∨ β = 2) (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, GreenLaws o u g →
      GradientBound u (ball o 2) α K → RootBound o g m M β L →
      GreenBound o u (2-(1-β/2)*(1-α)) C := by
  let B := max K (max (M^n) (L*n*M^(n-1)))
  have hKB : K ≤ B := le_max_left _ _
  have hB := hK.trans_le hKB
  have hM : M^n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hL' : L*n*M^(n-1) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hn' : 0 < n := by omega
  let κ := m^n/((n:ℝ)*B)^(n-1)
  have hP := Parameters.of_alpha hn hα hα1 hB (show 0 < κ by unfold κ; positivity)
    (pow_pos hm n)
  have hest : ∃ C : ℝ, 0 < C ∧
      InteriorEstimate o n (1-α) β B κ (m^n) C (2-(1-β/2)*(1-α)) := by
    rcases hβ with h | h
    · exact holder_interior o hP h.1 h.2
    · subst β
      simpa using quadratic_interior o hP
  obtain ⟨C,hC,h⟩ := hest
  refine ⟨C,hC,?_⟩
  intro u g laws hg hr
  exact h u _ (green u) (averageHessian u)
    (laws.scales hn' (alpha_positive hn hα).le hB hm hL hM hL' (hg.enlarge hKB) hr)
    laws.to_comparison

/-- Positive Hölder density branch, with the exact power in (3.2). -/
theorem holder_green_error (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, GreenLaws o u g →
      GradientBound u (ball o 2) α K →
      Continuous g → (∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      GreenBound o u (2-(1-β/2)*(1-α)) C := by
  obtain ⟨C,hC,h⟩ := green_error o hn hα hα1 (Or.inl ⟨hβ,hβ1⟩) hK hm
    (show 0 ≤ L/m^(n-1) by positivity) M
  exact ⟨C,hC,fun u g laws grad hg hval hf => h u g laws grad
    (RootBound.of_holder (by omega) hm hL hβ hg hval hf)⟩

/-- Quadratic branch, using the first inequality in (2.7) as input. -/
theorem quadratic_green_error (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, GreenLaws o u g →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ closedBall o 1, 0 ≤ g z ∧ g z ≤ M) →
      (∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
        IntervalIntegrable (fun s => s * ballMean g s z) volume 0 t) →
      (∀ s, 0 < s → s ≤ 1/2 → ∀ z ∈ closedBall o 1,
        m ≤ ballMean g s z ∧ g z - L*s^2/(4*((n:ℝ)+1)) ≤ ballMean g s z) →
      GreenBound o u 2 C := by
  obtain ⟨C,hC,h⟩ := green_error o hn hα hα1 (Or.inr rfl) hK hm
    (show 0 ≤ L/(8*((n:ℝ)+1)) by positivity) M
  refine ⟨C,hC,?_⟩
  intro u g laws grad hval hi hball
  simpa using h u g laws grad (RootBound.of_ball_means hval hi hball)

/-- One quantitative Hölder gain for the actual derivative. -/
theorem gradient_gain (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    let a := 1-contraction (1-β/2) (1-α) * (1-α)
    α < a ∧ a < 1 ∧ ∃ D : ℝ, 0 < D ∧ ∀ u g : ComplexModel n → ℝ, GreenLaws o u g →
      GradientBound u (ball o 2) α K →
      Continuous g → (∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      RealSmoothing (green u) o (1-α) R → GradientBound u (closedBall o (1/8)) a D := by
  intro a
  have hτ : 0 < 1-β/2 := by linarith
  have hτ1 : 1-β/2 < 1 := by linarith
  have hδ : 0 < 1-α := by linarith
  have hδ1 : 1-α ≤ 1 := by linarith [alpha_positive hn hα]
  obtain ⟨hσ,hσ1⟩ := contraction_bounds hτ hτ1 hδ hδ1
  have ha : α < a := by unfold a; nlinarith
  have ha1 : a < 1 := by unfold a; nlinarith
  have ha0 := (alpha_positive hn hα).trans ha
  have hpos : 0 < 1-(1/2:ℝ)^a :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha0)
  obtain ⟨C,hC,h⟩ := holder_green_error o hn hα hα1.le hβ hβ1 hK hm hL M
  let A := 3*R+4*C
  refine ⟨ha,ha1,A+2*(A/(1-(1/2:ℝ)^a)), by unfold A; positivity, ?_⟩
  intro u g laws grad hg hval hf hreal
  have hbound := h u g laws grad hg hval hf
  exact interpolated_gradient hτ hτ1 hδ hδ1 hR hC.le hreal
    (fun z hz => grad.diff z (closedBall_subset_ball (by norm_num) hz))
    (fun t ht ht1 z hz => by
      obtain ⟨hl,hu⟩ := hbound t ht ht1 z hz
      rwa [abs_of_nonneg hl])

end InteriorCMA
