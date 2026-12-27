import PDEWeak.RoughContactPowers

/-!
# Radius and amplitude for the contact argument

The chosen radius balances the initial gradient error against the
ellipticity floor. The same balance gives the amplitude identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace PDEWeak.RoughContact

variable {n : ℕ} {δ K κ θ : ℝ}

theorem radius (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hq : 0 < 2-(n:ℝ)*δ)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let h := aux n δ K κ θ
    let b := floorValue n δ K κ θ
    0 < h ∧ h ≤ 1/2 ∧ 0 < b ∧ b ≤ 1 ∧ 4*K*h^(2-δ) = θ*b := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hK' := zero_lt_one.trans_le hK
  let h := aux n δ K κ θ
  have hh : 0 < h := by unfold h aux; positivity
  have he : h^(2-(n:ℝ)*δ) = θ*κ/(4*K) := by
    unfold h aux
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hh' : h ≤ 1/2 := by
    apply (Real.rpow_le_rpow_iff hh.le (by norm_num : (0:ℝ) ≤ 1/2) hq).mp
    rw [he]
    calc
      _ ≤ ((1:ℝ)/2)^(2:ℝ) := by
        rw [Real.rpow_two, div_le_iff₀ (by positivity)]
        linarith only [hK, mul_le_one₀ hθ1.le hκ.le hκ1]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (sub_le_self _ (by positivity))
  have hp : 0 ≤ ((n:ℝ)-1)*δ := mul_nonneg (by linarith) hδ
  have hu := Real.rpow_le_one hh.le (hh'.trans (by norm_num : (1:ℝ)/2 ≤ 1)) hp
  change 0 < h ∧ h ≤ 1/2 ∧ 0 < κ*h^(((n:ℝ)-1)*δ) ∧ κ*h^(((n:ℝ)-1)*δ) ≤ 1 ∧
    4*K*h^(2-δ) = θ*(κ*h^(((n:ℝ)-1)*δ))
  refine ⟨hh, hh', by positivity, mul_le_one₀ hκ1 (by positivity) hu, ?_⟩
  rw [show 2-δ = (2-(n:ℝ)*δ) + ((n:ℝ)-1)*δ by ring, Real.rpow_add hh, he]
  field_simp

theorem amplitude (hK : 0 < K) (hθ : 0 < θ) {h b M : ℝ} (hb : 0 < b) (hh : 0 < h)
    (he : 4*K*h^(2-δ) = θ*b) (hM : 0 < M) (hM' : M ≤ K*h^(2-δ)) :
    let A := 4*M/b
    0 < A ∧ A ≤ θ ∧ A*(K*h^(2-δ)) = θ*M := by
  have heq : 4*M/b*(K*h^(2-δ)) = θ*M := by
    calc
      _ = (4*K*h^(2-δ))*M/b := by ring
      _ = _ := by rw [he]; field_simp
  refine ⟨by positivity, ?_, heq⟩
  apply le_of_mul_le_mul_right _ (show 0 < K*h^(2-δ) by positivity)
  rw [heq]
  exact mul_le_mul_of_nonneg_left hM' hθ.le

end PDEWeak.RoughContact
