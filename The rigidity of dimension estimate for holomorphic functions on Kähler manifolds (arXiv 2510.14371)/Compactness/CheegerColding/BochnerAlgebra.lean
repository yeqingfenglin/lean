import CheegerColding.EnergyParts

/-!
# Cancellation of the two weak tests

Here η is the smooth cutoff, b is the negative radial derivative of
the decreasing cutoff, and t is the size of the energy gradient.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CheegerColding



/-- Coefficient of the squared defect in the Hessian estimate. -/
def bochnerCost (L C : ℝ) : ℝ := (5*L)^2 + (L + C*L) + 1

theorem bochnerCost_pos {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    0 < bochnerCost L C := by unfold bochnerCost; positivity

private theorem mixed_energy_bound {δ t r a b η L Q p l : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (hr : |r| ≤ t) (ha : |a| ≤ 2*L*t)
    (hL : 0 ≤ L) (hb : 0 ≤ b) (hbL : b ≤ L) (he : η*b=b) (hη : 0 ≤ η)
    (hQ : δ ≤ Q) (hp : 0 ≤ p) (hl : 0 ≤ l) (hl' : l ≤ 1) (hd : l*Q=p) :
    δ*b*l*r - 2*η*p*a - η^2*l*t^2 ≤ (5*L)^2*Q^2 := by
  have hQ' := hδ.le.trans hQ
  have hr' := (le_abs_self r).trans hr
  have h₁ : δ*b*l*r ≤ η*L*l*Q*t := by
    calc
      _ = η*b*l*δ*r := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ ≤ _ := by gcongr
  have h₂ : -(2*η*p*a) ≤ 2*η*(l*Q)*(2*L*t) := by
    rw [hd,← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs a).trans ha) (by positivity)
  have h₃ : (η*t)*(5*L*Q) ≤ (η*t)^2 + (5*L*Q)^2 := by
    nlinarith only [sq_nonneg (η*t-5*L*Q),sq_nonneg (η*t),sq_nonneg (5*L*Q)]
  have h₄ := mul_le_of_le_one_left (sq_nonneg (5*L*Q)) hl'
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hl,h₄]

/-- Pointwise cancellation. The two tests are added before integration.
The contact with the negative part removes the bad sign in the radial
term, and the positive part supplies a negative gradient square. -/
theorem bochner_test_algebra {δ t r a b d η L C s K χ H Δ : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (hr : |r| ≤ t) (ha : |a| ≤ 2*L*t)
    (hL : 0 ≤ L) (hb : 0 ≤ b) (hbL : b ≤ L) (hd : d ≤ L)
    (he : η*b=b) (hη : 0 ≤ η) (hη' : η ≤ 1) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hH : 0 ≤ H) (hΔ : 2*H ≤ Δ + K) :
    let p := posDefect δ s
    let l := deriv (posDefect δ) s
    let W := δ*χ + η^2*p
    let T := d * (p-(s-1)) + b * (l*r-r) + C*(b*(p-(s-1)))
    let G := δ*(-b*r) + (2*η*p*a + η^2*l*t^2)
    2*δ*χ*H + δ*T ≤ W*Δ + G + (bochnerCost L C * ((s-1)^2 + δ^2) + K^2) := by
  let Q := Real.sqrt ((s-1)^2+δ^2)
  have hQ₂ : Q^2 = (s-1)^2+δ^2 := Real.sq_sqrt (by positivity)
  obtain ⟨hp,hp',hn,hn',hQ,hder,hl,hl'⟩ := posDefect_data hδ s
  have hQ' : 0 ≤ Q := hδ.le.trans hQ
  let p := posDefect δ s
  let W := δ*χ + η^2*p
  have hw₁ : δ*χ ≤ W := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp)
  have hw₂ : W ≤ 2*Q := by
    have h1 := (mul_le_of_le_one_right hδ.le hχ').trans hQ
    have h2 := (mul_le_of_le_one_left hp
      (show η^2 ≤ 1 by nlinarith only [hη,hη'])).trans hp'
    dsimp only [W,p,Q]
    linarith only [h1,h2]
  have hw : 0 ≤ W := (mul_nonneg hδ.le hχ).trans hw₁
  have hw₃ : 2*δ*χ*H ≤ W*Δ + (Q^2 + K^2) := by
    linarith only [mul_le_mul_of_nonneg_left hΔ hw, mul_le_mul_of_nonneg_right hw₁ hH,
      mul_le_mul_of_nonneg_right hw₂ hK, sq_nonneg (Q-K)]
  have hn₂ : δ * (d + C*b) * (p - (s-1)) ≤ (L+C*L)*Q^2 := by
    have hn₁ : δ*(p-(s-1)) ≤ Q^2 := by
      rw [sq]
      exact mul_le_mul hQ hn' hn hQ'
    rw [mul_comm δ, mul_assoc]
    exact mul_le_mul (add_le_add hd (mul_le_mul_of_nonneg_left hbL hC))
      hn₁ (mul_nonneg hδ.le hn) (by positivity)
  have hmix := mixed_energy_bound hδ ht hr ha hL hb hbL he hη hQ hp hl hl' hder
  dsimp only [W,p,Q] at hw₃ hn₂ hQ₂
  dsimp only [bochnerCost]
  rw [← hQ₂]
  linarith only [hw₃,hn₂,hmix]

end CheegerColding
