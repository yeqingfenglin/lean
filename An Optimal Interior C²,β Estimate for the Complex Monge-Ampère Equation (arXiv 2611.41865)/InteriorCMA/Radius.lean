import InteriorCMA.Weighted

/-!
# The radius choices

The contact comparison gives a bound whenever h fits in the available
ball. This file makes both choices of h and handles the complementary
range. For the quadratic density error one may choose h locally at once,
avoiding a separate dilation and improving the power of the radius.
-/
set_option autoImplicit false
namespace InteriorCMA

theorem half_of_power {q c r h : ℝ} (hq : 0 < q) (hq' : q ≤ 2)
    (hc : c ≤ 1/4) (hr : 0 < r) (hr1 : r ≤ 1) (hh : 0 < h)
    (hfit : h^q ≤ c*r^2) : h ≤ 1/2 := by
  apply (Real.rpow_le_rpow_iff hh.le (by norm_num) hq).mp
  have H := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hq'
  rw [Real.rpow_two] at H
  have hr' : r^2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

theorem radius_power {r c γ : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (c * r^2)^(-γ/2) = c^(-γ/2) * r^(-γ) := by
  rw [Real.mul_rpow hc.le (sq_nonneg r), ← Real.rpow_two r, ← Real.rpow_mul hr.le]
  congr 2
  ring

/-- All branches in Proposition 3.1, with the exact radius exponent. -/
theorem holder_radii {t r c β δ q K B θ M Q : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1/4)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hq : 0 < q) (hq' : q ≤ 2)
    (hK : 0 < K) (hB : 0 ≤ B) (hM : 0 ≤ θ*M)
    (hrough : Q ≤ K*t^(2-δ))
    (hscale : ∀ h : ℝ, 0 < h → h ≤ 1/2 → h^q ≤ c*r^2 →
      t^β*h^2 ≤ t^2 → Q ≤ θ*M + B*t^2*h^(-δ)) :
    let τ := 1-β/2
    let γ := β*δ/(τ*q)
    Q ≤ θ*M + r^(-γ) * ((B + K*c^(-γ/2))*t^(2-τ*δ)) := by
  intro τ γ
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hh : 0 < t^τ := by positivity
  by_cases hfit : (t^τ)^q ≤ c*r^2
  · have hb : t^β*(t^τ)^2 = t^2 := by
      rw [← Real.rpow_two (t^τ), ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
        show β+τ*2 = 2 by dsimp [τ]; ring, Real.rpow_two]
    apply (hscale _ hh (half_of_power hq hq' hc1 hr hr1 hh hfit) hfit hb.le).trans
    apply add_le_add_right
    have hfact : t^2*(t^τ)^(-δ) = t^(2-τ*δ) := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_two t, ← Real.rpow_add ht]
      congr 1
      ring
    rw [mul_assoc B, hfact]
    have hr' : 1 ≤ r^(-γ) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hr hr1
        (neg_nonpos.mpr hγ.le)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hr')
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hcmp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < c*r^2)
      (le_of_not_ge hfit) (show -γ/2 ≤ 0 by linarith)
    have he : τ * (q * (-γ/2)) = -(β*δ)/2 := by
      unfold γ
      field_simp
    rw [← Real.rpow_mul hh.le, ← Real.rpow_mul ht.le, he, radius_power hr hc] at hcmp
    have hid : t^(2-δ) = t^(2-τ*δ) * t^(-(β*δ)/2) := by
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [τ]
      ring
    rw [hid] at hrough
    have h1 := mul_le_mul_of_nonneg_left hcmp
      (show 0 ≤ K*t^(2-τ*δ) by positivity)
    linarith [show 0 ≤ r^(-γ)*B*t^(2-τ*δ) by positivity]

/-- Direct local version of Propositions 4.1 and 4.2. At r=1 this is
the fixed radius (4.2). The contact bound used here compares the two
Hessians by the same determinant argument as in Proposition 3.1. -/
theorem quadratic_radii {t r c δ q B θ M Q : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1/4)
    (hq : 0 < q) (hq' : q ≤ 2)
    (hscale : ∀ h : ℝ, 0 < h → h ≤ 1/2 → h^q ≤ c*r^2 →
      t^(2:ℝ)*h^2 ≤ t^2 → Q ≤ θ*M + B*t^2*h^(-δ)) :
    let γ := 2*δ/q
    Q ≤ θ*M + r^(-γ) * ((B*c^(-γ/2))*t^2) := by
  intro γ
  let h := (c*r^2)^(q⁻¹)
  have hh : 0 < h := by dsimp [h]; positivity
  have he : h^q = c*r^2 := Real.rpow_inv_rpow (by positivity) hq.ne'
  have hh1 := half_of_power hq hq' hc1 hr hr1 hh he.le
  have hβ : t^(2:ℝ)*h^2 ≤ t^2 := by
    rw [Real.rpow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hpow : h^(-δ) = c^(-γ/2) * r^(-γ) := by
    unfold h
    rw [← Real.rpow_mul (by positivity : 0 ≤ c*r^2),
      show q⁻¹*(-δ) = -γ/2 by dsimp [γ]; ring, radius_power hr hc]
  apply (hscale h hh hh1 he.le hβ).trans
  rw [hpow]
  exact le_of_eq (by ring)

end InteriorCMA
