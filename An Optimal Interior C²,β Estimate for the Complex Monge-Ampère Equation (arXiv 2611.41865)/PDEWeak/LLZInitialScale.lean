import PDEWeak.LLZCampanatoJets
import InteriorCMA.Dilation

/-!
# The two radii in the initial regularity estimate

Given a comparison on the ball of radius r, the Taylor estimate for
the model is applied at relative radius r^(β/4). In the original
coordinates both errors are then of order at least 2+β/16.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric InteriorCMA
noncomputable section
namespace PDEWeak.Initial
open Campanato

variable {β D C R r t : ℝ}

theorem radii (hβ : 0 < β) (hR : 0 < R) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, 0 < s → s ≤ S → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      r ≤ 1 ∧ r^(β/4) ≤ 1/64 ∧ s = r * r^(β/4) := by
  let T := min (min R 1) ((1/64:ℝ)^((β/4)⁻¹))
  have hT : 0 < T := by unfold T; positivity
  have ha : 0 < β/4 := by positivity
  have hb : 0 < 1+β/4 := by positivity
  refine ⟨T^(1+β/4),by positivity,?_⟩
  intro s hs hs'
  let r := s ^ ((1+β/4)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : r^(1+β/4) = s := Real.rpow_inv_rpow hs.le hb.ne'
  have hrT : r ≤ T := (Real.rpow_le_rpow_iff hr.le hT.le hb).mp (he.le.trans hs')
  obtain ⟨h,h'⟩ := le_min_iff.mp hrT
  refine ⟨r,hr,(le_min_iff.mp h).1,(le_min_iff.mp h).2,?_,?_⟩
  · exact (Real.rpow_le_rpow hr.le h' ha.le).trans_eq
      (Real.rpow_inv_rpow (by norm_num) ha.ne')
  rw [Real.rpow_add hr,Real.rpow_one] at he
  exact he.symm

theorem two_errors (hβ : 0 < β) (hβ1 : β < 1) (hD : 0 ≤ D) (hC : 0 < C)
    (hr : 0 < r) (hr' : r ≤ 1) :
    r^2 * (D*r^β + C*(D*r^(-(β/64)))*(r^(β/4))^(2+(1/2:ℝ))) ≤
      (D+C*D) * (r*r^(β/4))^(2+β/16) := by
  have h1 : (1+β/4)*(2+β/16) ≤ 2+β := by nlinarith
  have h2 : (1+β/4)*(2+β/16) ≤ 2+(-(β/64)+(β/4)*(2+(1/2:ℝ))) := by nlinarith
  have he : r*r^(β/4) = r^(1+β/4) := by rw [Real.rpow_add hr,Real.rpow_one]
  rw [he,← Real.rpow_mul hr.le (1+β/4)]
  calc
    _ = D*r^(2+β) + C*D*r^(2+(-(β/64)+(β/4)*(2+(1/2:ℝ)))) := by
      rw [Real.rpow_add hr, Real.rpow_add hr 2, Real.rpow_add hr (-(β/64)),
        Real.rpow_mul hr.le (β/4), Real.rpow_two]
      ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr' h1) hD)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr' h2) (by positivity))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {u v : E → ℝ} {A B K : ℝ}

theorem comparison_unzoom (hr : 0 < r) (ht : t ≤ 1/16)
    (hc : ∀ y ∈ closedBall (0:E) (1/16), |zoom p r u y - v y| ≤ A)
    (hv : Approx v 0 t B) (herr : r^2 * (A+B) ≤ K) :
    Approx u p (r*t) K := by
  obtain ⟨c,L,H,hs,h⟩ := hv
  refine ⟨r^2*c,r • L,H,hs,?_⟩
  intro x hx
  let y := r⁻¹ • (x-p)
  have hy : y ∈ closedBall (0:E) t := by
    rw [mem_closedBall,dist_zero_right]
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,← dist_eq_norm]
    exact hx
  have hu : r^2 * zoom p r u y = u x := by
    unfold zoom y
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel,mul_inv_cancel_left₀ (sq_pos_of_pos hr).ne']
  have hp : r^2 * poly c L H (y-0) = poly (r^2*c) (r • L) H (x-p) := by
    simp only [poly,y,sub_zero,map_smul,smul_apply,smul_eq_mul]
    field_simp
  have ht' := (abs_sub_le (zoom p r u y) (v y) (poly c L H (y-0))).trans
    (add_le_add (hc y (closedBall_subset_closedBall ht hy)) (h y hy))
  have ht'' := (mul_le_mul_of_nonneg_left ht' (sq_nonneg r)).trans herr
  rwa [← abs_of_nonneg (sq_nonneg r),← abs_mul,mul_sub,hu,hp] at ht''

end PDEWeak.Initial
