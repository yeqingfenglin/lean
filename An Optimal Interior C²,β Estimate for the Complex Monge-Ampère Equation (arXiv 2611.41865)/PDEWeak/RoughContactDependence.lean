import PDEWeak.RoughContactUnit

/-!
# Dependence of the contact constant on the initial gradient bound

The lower eigenvalue constant carries a factor `1 / K^(n-1)`. The resulting
change in the auxiliary radius yields two different powers of K. The
larger power is exactly the exponent in the unit ball estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000

noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {δ K κ θ m G D : ℝ}

theorem aux_power (hn : 2 ≤ n) (hK : 1 ≤ K) (hκ : 0 < κ) (hθ : 0 < θ) :
    aux n δ K (κ*(K^(n-1))⁻¹) θ =
      K^(-(n:ℝ)/(2-(n:ℝ)*δ)) * aux n δ 1 κ θ := by
  have hp := zero_lt_one.trans_le hK
  have he : θ*(κ*(K^(n-1))⁻¹)/(4*K) = K^(-(n:ℝ))*(θ*κ/(4*1)) := by
    rw [Real.rpow_neg hp.le,Real.rpow_natCast,
      show K^n = K^(n-1)*K by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    field_simp
  unfold aux
  rw [he,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hp.le,
    div_eq_mul_inv (-(n:ℝ))]

theorem floor_power (hn : 2 ≤ n) (hq : 0 < 2-(n:ℝ)*δ)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hθ : 0 < θ) :
    floorValue n δ K (κ*(K^(n-1))⁻¹) θ =
      K^(-(2*((n:ℝ)-1))/(2-(n:ℝ)*δ)) * floorValue n δ 1 κ θ := by
  have hp := zero_lt_one.trans_le hK
  have haux : 0 < aux n δ 1 κ θ := by unfold aux; positivity
  have hk : (K^(n-1))⁻¹ = K^(-((n:ℝ)-1)) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hp.le,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  have he : -(2*((n:ℝ)-1))/(2-(n:ℝ)*δ) =
      -((n:ℝ)-1) + (-(n:ℝ)/(2-(n:ℝ)*δ))*(((n:ℝ)-1)*δ) := by
    rw [div_mul_eq_mul_div,div_eq_iff hq.ne',add_mul,div_mul_cancel₀ _ hq.ne']
    ring
  unfold floorValue
  rw [aux_power hn hK hκ hθ,Real.mul_rpow (by positivity) haux.le,← Real.rpow_mul hp.le,
    hk,he,Real.rpow_add hp]
  ring

/-- Exact power bound, including a Lipschitz initial gradient. The trace
term scales by equality, so the comparison is independent of its sign. -/
theorem cost_power (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hq : 0 < 2-(n:ℝ)*δ)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hθ : 0 < θ) :
    cost n δ m G D K (κ*(K^(n-1))⁻¹) θ ≤
      K^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*δ)) * cost n δ m G D 1 κ θ := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hK
  have haux : 0 < aux n δ 1 κ θ := by unfold aux; positivity
  have hs : K * (aux n δ K (κ*(K^(n-1))⁻¹) θ)^(-δ) =
      K^(2/(2-(n:ℝ)*δ)) * (aux n δ 1 κ θ)^(-δ) := by
    have he : 2/(2-(n:ℝ)*δ) = 1 + (-(n:ℝ)/(2-(n:ℝ)*δ))*(-δ) := by
      rw [div_mul_eq_mul_div,div_eq_iff hq.ne',add_mul,div_mul_cancel₀ _ hq.ne']
      ring
    rw [aux_power hn hK hκ hθ,Real.mul_rpow (by positivity) haux.le,
      ← Real.rpow_mul hp.le,he,Real.rpow_add hp,Real.rpow_one,mul_assoc]
  have ht : (floorValue n δ K (κ*(K^(n-1))⁻¹) θ ^ (n-1))⁻¹ =
      K^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*δ)) * (floorValue n δ 1 κ θ ^ (n-1))⁻¹ := by
    have he : -(2*((n:ℝ)-1))/(2-(n:ℝ)*δ) * ((n-1:ℕ):ℝ) =
        -(2*((n:ℝ)-1)^2/(2-(n:ℝ)*δ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      ring
    rw [floor_power hn hq hK hκ hθ,mul_pow,← Real.rpow_mul_natCast hp.le,he,
      Real.rpow_neg hp.le,mul_inv,inv_inv]
  have h₁ : 1 ≤ 2/(2-(n:ℝ)*δ) := by
    rw [le_div_iff₀ hq,one_mul]
    exact sub_le_self _ (by positivity)
  have h₂ : 2/(2-(n:ℝ)*δ) ≤ 2*((n:ℝ)-1)^2/(2-(n:ℝ)*δ) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-2)]) hq.le
  have hsmall := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK h₂)
    (Real.rpow_nonneg haux.le (-δ))
  have hunit := Real.one_le_rpow hK (zero_le_one.trans (h₁.trans h₂))
  unfold cost
  rw [hs,ht,one_mul]
  linarith only [hsmall,hunit]

end PDEWeak.RoughContact
