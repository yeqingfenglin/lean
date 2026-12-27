import PDEWeak.MixedContinuous
import PDEWeak.InteriorGain
import PDEWeak.InteriorExtensions

/-! # Interior estimates from the weak equation

The Hölder density argument starts from the data on the original open
ball. The conditional rough estimates here expose two intermediate inputs.
RoughTheorem derives the full estimate from the original hypotheses.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set MeasureTheory InteriorCMA
open InteriorCMA.Annuli InteriorCMA.Density
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β K m M L U H : ℝ}

/-- Lowering a Hölder exponent on sets of diameter at most four. -/
private theorem lower_power {d γ η : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 4)
    (hg : 0 < γ) (hle : γ ≤ η) : d ^ η ≤ 4 ^ (η - γ) * d ^ γ := by
  rcases hd.eq_or_lt with he | hp
  · rw [← he,Real.zero_rpow (hg.trans_le hle).ne',Real.zero_rpow hg.ne',mul_zero]
  calc
    _ = d ^ (η - γ) * d ^ γ := by rw [← Real.rpow_add hp,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd hd' (sub_nonneg.mpr hle)) (by positivity)

/-- Any prescribed sub-Lipschitz gradient exponent, uniformly on B₃/₂.
Using a smaller density exponent makes the iteration threshold arbitrarily
close to one. No global representatives occur in the conclusion or inputs. -/
theorem holder_arbitrary_from_BT (o : ComplexModel n) {γ : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hK : 0 < K) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ u f : ComplexModel n → ℝ, BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      GradientBound u (ball o (3/2)) γ D := by
  let b := min β (1-γ)
  have hb : 0 < b := lt_min hβ (sub_pos.mpr hγ1)
  have hbβ : b ≤ β := min_le_left _ _
  have hbγ : b ≤ 1-γ := min_le_right _ _
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : 1 ≤ (n:ℝ)*(2+b)-1 := by nlinarith
  obtain ⟨η,D,hη,_,hD,h⟩ := holder_three_halves_of_mixed o hn hα hα1 hb
    (hbβ.trans_lt hβ1) hK hm M (show 0 ≤ L * 4 ^ (β - b) by positivity)
  have hγη : γ ≤ η := by linarith [div_le_self hb.le hden]
  refine ⟨D * 4 ^ (η - γ),by positivity,?_⟩
  intro u f hs grad hv hh
  have ha := alpha_positive hn hα
  obtain ⟨v,g,hu,hf,heu,hef,ht⟩ := interior_extensions hs ha hβ hK grad hh
  have hd := gradient_congr isOpen_ball heu grad
  have hmix := ht.mixed_continuous (by omega) hu (hd.one ha) hf
  have hval (x) (hx : x ∈ ball o 2) : m ≤ g x ∧ g x ≤ M := by
    rw [← hef hx]
    exact hv x hx
  have hmod (x) (hx : x ∈ ball o 2) (y) (hy : y ∈ ball o 2) :
      |g x - g y| ≤ L * 4 ^ (β - b) * dist y x ^ b := by
    have hdist : dist y x ≤ 4 := by
      linarith [dist_triangle_right y x o,mem_ball.mp hx,mem_ball.mp hy]
    rw [← hef hx,← hef hy,mul_assoc]
    exact (hh x hx y hy).trans
      (mul_le_mul_of_nonneg_left (lower_power dist_nonneg hdist hb hbβ) hL)
  have hgrad := h v g hu ht hd hf hval hmod hmix
  apply gradient_congr isOpen_ball (heu.symm.mono (ball_subset_ball (by norm_num : (3:ℝ)/2 ≤ 2)))
  refine ⟨hgrad.diff,?_⟩
  intro x hx y hy
  have hdist : dist y x ≤ 4 := by
    linarith [dist_triangle_right y x o,mem_ball.mp hx,mem_ball.mp hy]
  rw [mul_assoc]
  exact (hgrad.holder x hx y hy).trans
    (mul_le_mul_of_nonneg_left (lower_power dist_nonneg hdist hγ hγη) hD.le)

/-- The strict open interval in Li–Li–Zhang, Theorem 1.2, with a
half-unit margin for the final interior estimate. -/
theorem holder_from_BT (o : ComplexModel n)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η < 1 ∧ 0 < D ∧
      ∀ u f : ComplexModel n → ℝ, BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      GradientBound u (ball o (3/2)) η D := by
  -- Keep the given density exponent throughout Section 3. Only the final
  -- gradient exponent is lowered to fit the open interval in the citation.
  obtain ⟨η,D,hη,hη1,hD,h⟩ := holder_three_halves_of_mixed o hn hα hα1 hβ hβ1 hK hm M hL
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : β < (n:ℝ)*(2+β)-1 := by nlinarith
  obtain ⟨γ,hγ,hγη⟩ := exists_between hη
  have hγ0 : 0 < γ := (sub_pos.mpr ((div_lt_one (hβ.trans hden)).mpr hden)).trans hγ
  refine ⟨γ,D * 4 ^ (η - γ),hγ,hγη.trans_le hη1,by positivity,?_⟩
  intro u f hs grad hv hh
  have ha := alpha_positive hn hα
  obtain ⟨v,g,hu,hf,heu,hef,ht⟩ := interior_extensions hs ha hβ hK grad hh
  have hd := gradient_congr isOpen_ball heu grad
  have hmix := ht.mixed_continuous (by omega) hu (hd.one ha) hf
  have hgrad := h v g hu ht hd hf (fun x hx => by rw [← hef hx]; exact hv x hx)
    (fun x hx y hy => by rw [← hef hx,← hef hy]; exact hh x hx y hy) hmix
  apply gradient_congr isOpen_ball (heu.symm.mono (ball_subset_ball (by norm_num : (3:ℝ)/2 ≤ 2)))
  refine ⟨hgrad.diff,?_⟩
  intro x hx y hy
  have hdist : dist y x ≤ 4 := by
    linarith [dist_triangle_right y x o,mem_ball.mp hx,mem_ball.mp hy]
  rw [mul_assoc]
  exact (hgrad.holder x hx y hy).trans
    (mul_le_mul_of_nonneg_left (lower_power dist_nonneg hdist hγ0 hγη.le) hD.le)

/-- Section 4 with the original L¹ right hand side and its prescribed
distributional bound. No chart comparison or PSH assumption is left to
supply separately. -/
theorem interior_c11_from_BT (o : ComplexModel n)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : ComplexModel n → ℝ, Continuous u →
      BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ x ∂volume.restrict (ball o 2), m ≤ root f x) → Lower o (root f) L →
      (⨍ x in ball o 2, root f x) ≤ M →
      MixedEstimate o u (representative o (root f) L) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      (∀ z ∈ ball o 1, |u z| + ‖fderiv ℝ u z‖ ≤ C) ∧ GradientBound u (ball o 1) 1 C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := interior_c11 o (M := M) hn hα hα1 hK hm hL hU hH
  refine ⟨C,hC,?_⟩
  intro u f hu hs hb grad hf hfloor hl hav hmix hh
  obtain ⟨data,he⟩ := density_root_data hf hs.nonnegative hfloor hL hl
  refine h u f hu hs.equation.1.1 hb grad hf hs.nonnegative hfloor hl hav ?_ hh
  intro p hp
  exact hs.chart (by omega) hu.continuousOn he (fun _ hz => data.usc_pow hm.le hz)
    hmix (by norm_num) (by norm_num; exact hp)

end PDEWeak
