import CheegerColding.GramInverse

/-!
# A quantitative Parseval inequality

Expand the tested vector in the given basis. Pair the coefficient
error with the actual scalar product to keep just one factor of the
total Gram error, including when the tested vector is zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {v : Fin (n+1) → V} {L : ℝ}

theorem gram_parseval (hd : Module.finrank ℝ V = n+1)
    (hv : gramError v ≤ 1/2) (hm : ∀ i, ‖v i‖ ≤ L) (w : V) :
    |(∑ i, inner ℝ (v i) w ^ 2) - ‖w‖^2| ≤ 2*L^2*gramError v*‖w‖^2 := by
  have hcard : Fintype.card (Fin (n+1)) = Module.finrank ℝ V := (Fintype.card_fin _).trans hd.symm
  let b := basisOfLinearIndependentOfCardEqFinrank (gram_independent hv hm) hcard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c : Fin (n+1) → ℝ := b.repr w
  have he : ∑ i, c i • v i = w := by rw [← hb]; exact b.sum_repr w
  have hc (i) : |c i| ≤ 2 * ‖w‖ * L := by
    simpa only [he] using gram_coefficient_bound hv hm c i
  have hu : ‖w‖^2 = ∑ j, c j * inner ℝ (v j) w := by
    rw [← real_inner_self_eq_norm_sq,← he]
    simp only [sum_inner,real_inner_smul_left]
  have hp (j) : inner ℝ (v j) w - c j =
      ∑ i, c i * (inner ℝ (v i) (v j) - if i = j then 1 else 0) := by
    rw [real_inner_comm w,← he]
    simp only [sum_inner,real_inner_smul_left,mul_sub,Finset.sum_sub_distrib]
    simp
  have hL : 0 ≤ L := (norm_nonneg _).trans (hm 0)
  conv_lhs => rw [hu,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [gramError,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [pow_two,← sub_mul,hp,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_mul]
  have hi := (abs_real_inner_le_norm (v j) w).trans (mul_le_mul_of_nonneg_right (hm j) (norm_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)) hi (abs_nonneg _)
    (by positivity)).trans_eq ?_
  ring

theorem abs_norm_error {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a^2 - b^2| ≤ c*b^2) : |a-b| ≤ c*b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
      abs_of_nonneg (sq_nonneg a),mul_zero] at h
    have hz : a = 0 := by nlinarith
    simp [hz]
  apply le_of_mul_le_mul_right _ hb
  rw [mul_assoc,← sq]
  apply le_trans _ h
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb.le)]
  rw [mul_comm (a+b)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (abs_nonneg _)

end CheegerColding
