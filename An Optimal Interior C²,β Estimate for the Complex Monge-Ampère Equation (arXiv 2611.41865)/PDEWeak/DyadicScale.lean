import InteriorCMA.GreenRegularity

/-!
# Common dyadic scales for the Green estimate and polynomial approximation
-/
set_option autoImplicit false
open Filter Metric
open scoped Topology
noncomputable section
namespace PDEWeak.Campanato

variable {R : ℝ}

def scale (R : ℝ) (j : ℕ) : ℝ := R * (1/2:ℝ)^j

theorem scale_pos (hR : 0 < R) (j : ℕ) : 0 < scale R j := by unfold scale; positivity

theorem scale_le (hR : 0 < R) (j : ℕ) : scale R j ≤ R :=
  mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem scale_succ (R : ℝ) (j : ℕ) : scale R (j+1) = scale R j / 2 := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_cover {d : ℝ} (hd : 0 < d) (hR : d ≤ R) :
    ∃ j, d ≤ scale R j ∧ scale R j ≤ 2*d := by
  have hR' := hd.trans_le hR
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hR')
    ((div_le_one hR').mpr hR) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [lt_div_iff₀ hR',pow_succ] at hj
  rw [div_le_iff₀ hR'] at hj'
  unfold scale
  exact ⟨j,by linarith,by linarith⟩

def tailFactor (D a : ℝ) := D / (1-(1/2:ℝ)^a)

theorem tailFactor_pos {D a : ℝ} (hD : 0 < D) (ha : 0 < a) : 0 < tailFactor D a :=
  div_pos hD (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))

theorem scale_limit {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℕ → F} {D a : ℝ} (ha : 0 < a) (hR : 0 < R)
    (h : ∀ j, ‖f j - f (j+1)‖ ≤ D * scale R j ^ a) :
    ∃ v, Tendsto f atTop (𝓝 v) ∧ ∀ j, ‖f j-v‖ ≤ tailFactor D a * scale R j ^ a := by
  have hq := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha
  have he (j : ℕ) : scale R j ^ a = R^a * ((1/2:ℝ)^a)^j := by
    unfold scale
    rw [Real.mul_rpow hR.le (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  have hd (j : ℕ) : dist (f j) (f (j+1)) ≤ (D*R^a) * ((1/2:ℝ)^a)^j := by
    rw [dist_eq_norm,mul_assoc,← he]
    exact h j
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq hd)
  refine ⟨v,hv,?_⟩
  intro j
  rw [← dist_eq_norm]
  refine (dist_le_of_le_geometric_of_tendsto _ _ hq hd hv j).trans_eq ?_
  rw [he,tailFactor]
  ring

end PDEWeak.Campanato
