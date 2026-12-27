import InteriorRough

/-!
# A nonconstant example at the hypotheses of Li–Li–Zhang

Take the potential ‖z‖² on the radius-two ball in complex dimension two.
The density is one. The chosen exponents satisfy 7/8 < 9/10 < 1.
The proof checks the normalizing factor and all the norm inputs before
invoking the full-norm estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric InteriorCMA PDEWeak
open scoped NNReal ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

noncomputable section
namespace InteriorExample

local notation "X" => ComplexModel 2

private theorem derivative_bound (x : X) : ‖2 • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
  have h : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    intro y
    exact norm_inner_le_norm x y
  rw [two_smul,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h h)

private theorem power_bound {d : ℝ} (hd : 0 ≤ d) (hd4 : d ≤ 4) :
    2*d ≤ 8 * d ^ (9/10:ℝ) := by
  rcases le_total d 1 with h|h
  · have h1 : d ≤ d ^ (9/10:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        hd h (by norm_num) (show (9/10:ℝ) ≤ 1 by norm_num)
    linarith
  · have h1 := Real.one_le_rpow h (show (0:ℝ) ≤ 9/10 by norm_num)
    linarith

theorem quadratic :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 2 (fun z : X => ‖z‖^2) (ball 0 2) ∧
      c2HolderNorm (fun z : X => ‖z‖^2) (ball 0 1) (1/2) ≤ ENNReal.ofReal C := by
  let u := fun z : X => ‖z‖^2
  let f := fun _ : X => (1:ℝ)
  let Ω := interiorBall (0:X)
  have he : BTSolution Ω u f := by
    simpa only [complexHessian_norm_sq,Matrix.det_one,Complex.one_re] using
      BTSolution.of_smooth (isSmoothPshOn_norm_sq Ω)
  have h0 : supNormOn u Ω ≤ ENNReal.ofReal 4 := by
    apply (supNormOn_le_iff (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖z‖)]
    nlinarith [mem_ball_zero_iff.mp (show z ∈ ball 0 2 from hz),norm_nonneg z]
  have h1 : supNormOn (fderiv ℝ u) Ω ≤ ENNReal.ofReal 4 := by
    apply (supNormOn_le_iff (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro z hz
    unfold u
    rw [fderiv_norm_sq_apply]
    exact (derivative_bound z).trans (by
      linarith [mem_ball_zero_iff.mp (show z ∈ ball 0 2 from hz)])
  have h2 : holderSeminormOn (fderiv ℝ u) Ω (9/10) ≤ ENNReal.ofReal 8 := by
    apply (holderSeminormOn_le_iff (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (0:ℝ) ≤ 8)).mpr
    intro x hx y hy
    have hd : dist y x ≤ 4 := by
      linarith [mem_ball.mp (show x ∈ ball 0 2 from hx),mem_ball.mp (show y ∈ ball 0 2 from hy),
        dist_triangle_right y x (0:X)]
    unfold u
    rw [fderiv_norm_sq_apply,fderiv_norm_sq_apply,← smul_sub,← map_sub]
    exact (derivative_bound (y-x)).trans (by rw [← dist_eq_norm]; exact power_bound dist_nonneg hd)
  have hu : c1HolderNorm u Ω (9/10) ≤ ENNReal.ofReal 16 := by
    rw [show (16:ℝ) = 4+4+8 by norm_num,ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact add_le_add (add_le_add h0 h1) h2
  have hf : c0HolderNorm f Ω (1/2) ≤ ENNReal.ofReal 1 := by
    have h3 : supNormOn f Ω ≤ ENNReal.ofReal 1 :=
      (supNormOn_le_iff zero_le_one).mpr (fun _ _ => by simp [f])
    have h4 : holderSeminormOn f Ω (1/2) ≤ ENNReal.ofReal 0 :=
      (holderSeminormOn_le_iff (by norm_num) le_rfl).mpr (fun _ _ _ _ => by simp [f])
    simpa only [c0HolderNorm,ENNReal.ofReal_zero,add_zero] using add_le_add h3 h4
  have hroom : ∀ p ∈ ball (0:X) 1, ball p 1 ⊆ Ω := by
    intro p hp y hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hp,mem_ball.mp hy,dist_triangle y p (0:X)])
  obtain ⟨hs,hd⟩ := (ball_margin_iff_frontier_distance (Ω := Ω) (s := ball 0 1) one_pos).mp hroom
  obtain ⟨C,hC,h⟩ := li_li_zhang_boundary_distance (n := 2) (α := 1/2) (β := 9/10)
    (U := 16) (M := 1) (m := 1) (δ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) zero_le_one one_pos one_pos
  exact ⟨C,hC,h Ω (ball 0 1) hs hd u f (contDiff_norm_sq ℝ).contDiffOn
    (isSmoothPshOn_norm_sq Ω).2.1 he.top_eq hu hf (fun _ _ => le_rfl)⟩

end InteriorExample

#print axioms InteriorExample.quadratic
