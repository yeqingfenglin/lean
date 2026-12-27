import InteriorCMA.Estimates

/-!
# Scaling the two costs in the fixed-radius contact estimate

The larger of the two scaling exponents comes from the inverse
ellipticity bound raised to the power n - 1. Both formulas include
the case of a Lipschitz initial gradient.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {δ K κ θ a : ℝ}

def gamma (n : ℕ) (δ : ℝ) : ℝ :=
  2*((n:ℝ)-1)^2*δ/(2-(n:ℝ)*δ)

def aux (n : ℕ) (δ K κ θ : ℝ) : ℝ :=
  (θ*κ/(4*K))^((2-(n:ℝ)*δ)⁻¹)

def floorValue (n : ℕ) (δ K κ θ : ℝ) : ℝ :=
  κ * (aux n δ K κ θ)^(((n:ℝ)-1)*δ)

theorem small_exponent_le_gamma (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hq : 0 < 2-(n:ℝ)*δ) :
    2*δ/(2-(n:ℝ)*δ) ≤ gamma n δ := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 2 ≤ 2*((n:ℝ)-1)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hδ) hq.le

theorem gamma_ge (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hq : 0 < 2-(n:ℝ)*δ) :
    δ ≤ gamma n δ := by
  apply le_trans _ (small_exponent_le_gamma hn hδ hq)
  rw [le_div_iff₀ hq,mul_comm δ]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hδ

/-- The radius shrinks by the exact factor dictated by the rescaled
gradient bound and the lower bound on the eigenvalues. -/
theorem scaled_aux (n : ℕ) (δ : ℝ)
    (hK : 0 < K) (hκ : 0 < κ) (hθ : 0 < θ) (ha : 0 < a) :
    aux n δ (a^(-δ)*K) (κ*a^(((n:ℝ)-1)*δ)) θ =
      a^((n:ℝ)*δ/(2-(n:ℝ)*δ)) * aux n δ K κ θ := by
  have he : θ*(κ*a^(((n:ℝ)-1)*δ))/(4*(a^(-δ)*K)) =
      a^((n:ℝ)*δ)*(θ*κ/(4*K)) := by
    rw [show (n:ℝ)*δ = ((n:ℝ)-1)*δ - (-δ) by ring,Real.rpow_sub ha]
    field_simp
  unfold aux
  rw [he,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul ha.le,
    div_eq_mul_inv ((n:ℝ)*δ)]

theorem scaled_floor (hq : 0 < 2-(n:ℝ)*δ)
    (hK : 0 < K) (hκ : 0 < κ) (hθ : 0 < θ) (ha : 0 < a) :
    floorValue n δ (a^(-δ)*K) (κ*a^(((n:ℝ)-1)*δ)) θ =
      a^(2*((n:ℝ)-1)*δ/(2-(n:ℝ)*δ)) * floorValue n δ K κ θ := by
  have haux : 0 < aux n δ K κ θ := by unfold aux; positivity
  have he : 2*((n:ℝ)-1)*δ/(2-(n:ℝ)*δ) =
      ((n:ℝ)-1)*δ + ((n:ℝ)*δ/(2-(n:ℝ)*δ))*(((n:ℝ)-1)*δ) := by
    field_simp
    ring
  unfold floorValue
  rw [scaled_aux n δ hK hκ hθ ha, Real.mul_rpow (by positivity) haux.le,
    ← Real.rpow_mul ha.le, he, Real.rpow_add ha]
  ring

theorem scaled_cost (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hq : 0 < 2-(n:ℝ)*δ)
    (hK : 0 < K) (hκ : 0 < κ) (hθ : 0 < θ) (ha : 0 < a) (ha1 : a ≤ 1) :
    let K' := a^(-δ)*K
    let κ' := κ*a^(((n:ℝ)-1)*δ)
    K'*(aux n δ K' κ' θ)^(-δ) ≤ a^(-gamma n δ) * (K*(aux n δ K κ θ)^(-δ)) ∧
      (floorValue n δ K' κ' θ ^ (n-1))⁻¹ =
        a^(-gamma n δ) * (floorValue n δ K κ θ ^ (n-1))⁻¹ := by
  dsimp only
  constructor
  · have haux : 0 < aux n δ K κ θ := by unfold aux; positivity
    have he : -(2*δ/(2-(n:ℝ)*δ)) = -δ + ((n:ℝ)*δ/(2-(n:ℝ)*δ))*(-δ) := by
      rw [← neg_div,div_mul_eq_mul_div,div_eq_iff hq.ne',add_mul,div_mul_cancel₀ _ hq.ne']
      ring
    apply le_trans (b := a^(-(2*δ/(2-(n:ℝ)*δ))) * (K*(aux n δ K κ θ)^(-δ)))
    · rw [scaled_aux n δ hK hκ hθ ha, Real.mul_rpow (by positivity) haux.le,
        ← Real.rpow_mul ha.le, he, Real.rpow_add ha]
      exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ha ha1
        (neg_le_neg (small_exponent_le_gamma hn hδ hq))) (by positivity)
  have he : 2*((n:ℝ)-1)*δ/(2-(n:ℝ)*δ) * ((n-1:ℕ):ℝ) = gamma n δ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, gamma]
    ring
  rw [scaled_floor hq hK hκ hθ ha, mul_pow, ← Real.rpow_mul_natCast ha.le, he,
    Real.rpow_neg ha.le, mul_inv]

end PDEWeak.RoughContact
