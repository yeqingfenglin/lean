import CheegerColding.GramInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering orthogonality from three unit directions
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y z : V}
  {c d L δ : ℝ}

theorem unit_sum_direction (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : inner ℝ x y = d) (hn : 0 ≤ d) :
    ∃ (z : V) (c : ℝ), ‖z‖ = 1 ∧ 0 ≤ c ∧ c ≤ 2 ∧ c^2 = 2 + 2*d ∧ c • z = x + y := by
  let c := ‖x+y‖
  have hc : c^2 = 2 + 2*d := by
    unfold c
    rw [norm_add_sq_real,hx,hy,hd]
    ring
  have hp : 0 < c := by nlinarith [show 0 ≤ c from norm_nonneg _]
  refine ⟨c⁻¹ • (x+y),c,?_,hp.le,?_,hc,smul_inv_smul₀ hp.ne' _⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · exact (norm_add_le _ _).trans (by rw [hx,hy]; norm_num)

theorem sum_square_error (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L)
    (hz : ‖z‖ ≤ L) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (h : ‖x+y-c • z‖ ≤ 2*L*δ) :
    |‖x+y‖^2 - c^2 * ‖z‖^2| ≤ 8 * L^2 * δ := by
  have he : ‖c • z‖ = c*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  have h₁ := (norm_add_le x y).trans (add_le_add hx hy)
  have h₂ : ‖c • z‖ ≤ 2*L := he.trans_le (mul_le_mul hc' hz (norm_nonneg _) (by norm_num))
  have h₃ := (abs_norm_sub_norm_le (x+y) (c • z)).trans h
  have h₄ : |‖x+y‖+‖c • z‖| ≤ 4*L := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖x+y‖+‖c • z‖)]
    linarith only [h₁,h₂]
  rw [← mul_pow,← he,sq_sub_sq,abs_mul]
  exact (mul_le_mul h₄ h₃ (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem polarized_error (hL : 0 ≤ L) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L)
    (hz : ‖z‖ ≤ L) (hc : 0 ≤ c) (hc' : c ≤ 2) (hd : c^2 = 2 + 2*d)
    (h : ‖x+y-c • z‖ ≤ 2*L*δ) :
    |inner ℝ x y - d| ≤ 4*L^2*δ + |‖x‖^2-1| + |‖y‖^2-1| + 2*|‖z‖^2-1| := by
  have hh := sum_square_error hL hx hy hz hc hc' h
  rw [norm_add_sq_real] at hh
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hc' 2)
    (abs_nonneg (‖z‖^2-1))
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (‖z‖^2-1)) (sq_nonneg c)
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs (‖z‖^2-1)) (sq_nonneg c)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,h₁,h₂,h₃,hd,
    le_abs_self (‖x‖^2-1),neg_le_abs (‖x‖^2-1),le_abs_self (‖y‖^2-1),neg_le_abs (‖y‖^2-1)]

theorem approximate_linear_relation {a b z₁ a' b' z' : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 2) (he : c*z' = a'+b')
    (ha : |a-a'| ≤ δ) (hb : |b-b'| ≤ δ) (hz : |z₁-z'| ≤ δ) :
    |a+b+(-c)*z₁| ≤ 4*δ := by
  have h := mul_le_mul hc' hz (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hc,← abs_mul] at h
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp h).1,(abs_le.mp h).2,he]

end CheegerColding
