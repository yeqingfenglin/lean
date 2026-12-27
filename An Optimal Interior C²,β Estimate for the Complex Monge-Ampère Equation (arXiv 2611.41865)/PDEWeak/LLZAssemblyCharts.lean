import PDEWeak.LLZScale

/-!
# Normalizing the comparison charts

The smaller gradient ball leaves a uniform margin for the charts.
Subtracting the affine tangent to the scaled potential removes the
large value and gradient produced by the quadratic normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set InteriorCMA Filter
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.LLZAssembly

variable {n : ℕ} {o p : ComplexModel n} {u v f : ComplexModel n → ℝ}
    {r β D σ U L m M T : ℝ}
local notation "X" => ComplexModel n

private theorem size {x : X} (hr : 0 < r) (hr1 : r ≤ 1)
    (hu : |u (p+r • x)| + ‖fderiv ℝ u (p+r • x)‖ ≤ U)
    (hd : DifferentiableAt ℝ u (p+r • x)) :
    |zoom p r u x| + ‖fderiv ℝ (zoom p r u) x‖ ≤ U/r^2 := by
  have h : r⁻¹ ≤ (r^2)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hr) (by nlinarith)
  rw [(zoom_derivative hr hd).2, norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    zoom,abs_mul,abs_of_pos (by positivity : 0 < (r^2)⁻¹),div_eq_inv_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans
    ((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

theorem normalize (hp : p ∈ ball o (9/8)) (hr : 0 < r) (hr1 : r ≤ 1/16)
    (hs : BTSolution ⟨ball o (3/2),isOpen_ball⟩ u f)
    (hu : ∀ z ∈ ball o (3/2), |u z| + ‖fderiv ℝ u z‖ ≤ U)
    (hg : GradientBound u (ball o (5/4)) (1-σ) D)
    (hf : ∀ z ∈ ball o (3/2), m ≤ f z ∧ f z ≤ M)
    (hh : ∀ x ∈ ball o (3/2), ∀ y ∈ ball o (3/2), |f x - f y| ≤ L * dist y x ^ β) :
    BTSolution (interiorBall 0) (zoom p r u) (pull p r f) ∧
    GradientBound (zoom p r u) (ball 0 2) (1-σ) (D*r^(-σ)) ∧
    (∀ x ∈ ball 0 2, |zoom p r u x| + ‖fderiv ℝ (zoom p r u) x‖ ≤ U/r^2) ∧
    (∀ x ∈ ball 0 2, m ≤ pull p r f x ∧ pull p r f x ≤ M) ∧
    ∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2,
      |pull p r f x - pull p r f y| ≤ L*r^β * dist y x ^ β := by
  have hi : ball p (r*2) ⊆ ball o (5/4) := by
    intro y hy
    apply mem_ball.mpr
    linarith [mem_ball.mp hp,mem_ball.mp hy,dist_triangle y p o]
  have hmap : MapsTo (fun z => p+r • z) (ball (0:X) 2) (ball o (3/2)) :=
    fun _ hz => ball_subset_ball (by norm_num : (5:ℝ)/4 ≤ 3/2) (hi (zoom_mem p hr hz))
  have hgrad : GradientBound u (ball p (r*2)) (1-σ) D :=
    ⟨fun z hz => hg.diff _ (hi hz),fun z hz w hw => hg.holder _ (hi hz) _ (hi hw)⟩
  have hz := GradientBound.zoom hr hgrad
  rw [sub_sub_cancel,mul_comm _ D] at hz
  refine ⟨hs.zoom hr hmap,hz,?_,fun _ hx => hf _ (hmap hx),pull_holder hr hmap hh⟩
  intro x hx
  exact size hr (by linarith) (hu _ (hmap hx)) (hgrad.diff _ (zoom_mem p hr hx))

theorem density_upper (hβ : 0 < β)
    (hh : ∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, |f x-f y| ≤ L * dist y x ^ β) :
    ∀ x ∈ ball (0:X) 1, UpperSemicontinuousAt f x := by
  intro x hx
  have hi : x ∈ ball (0:X) 2 := ball_subset_ball (by norm_num) hx
  apply ContinuousAt.upperSemicontinuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y => L * dist y x ^ β) :=
    continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp
      (continuous_id.dist continuous_const))
  have hε' : L * dist x x ^ β < ε := by simpa [Real.zero_rpow hβ.ne'] using hε
  filter_upwards [isOpen_ball.mem_nhds hi,(hc.tendsto x).eventually (gt_mem_nhds hε')] with y hy h
  rw [dist_comm,Real.dist_eq]
  exact (hh x hi y hy).trans_lt h

private theorem affine_error {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hg : GradientBound u (ball 0 2) γ B) {x : X} (hx : x ∈ closedBall (0:X) (1/16)) :
    |u x - (u 0 + fderiv ℝ u 0 x)| ≤ B := by
  have hi : ball (0:X) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have ho : (0:X) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hx' : x ∈ ball (0:X) 1 := closedBall_subset_ball (by norm_num) hx
  have hb (z) (hz : z ∈ ball (0:X) 1) : ‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ B :=
    (hg.holder _ (hi ho) _ (hi hz)).trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one dist_nonneg (mem_ball.mp hz).le hγ))
  have h := (convex_ball (0:X) 1).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hg.diff _ (hi hz)) hb ho hx'
  rw [Real.norm_eq_abs,sub_zero,sub_sub] at h
  exact h.trans (mul_le_of_le_one_right hB (mem_ball_zero_iff.mp hx').le)

theorem affine (hβ : 0 < β) (hσ1 : σ ≤ 1/4) (hσβ : σ ≤ β/64) (hD : 0 < D)
    (hT : 1 ≤ T) (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : GradientBound u (ball 0 2) (1-σ) (D*r^(-σ)))
    (hc : ∀ x ∈ closedBall (0:X) (1/16), |u x-v x| ≤ T*r^β) :
    ∀ x ∈ closedBall (0:X) (1/16), |v x - (u 0 + fderiv ℝ u 0 x)| ≤
      (T+D)*r^(-(β/64)) := by
  intro x hx
  apply (abs_sub_le _ (u x) _).trans
  rw [add_mul,abs_sub_comm (v x)]
  exact add_le_add ((hc _ hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) (zero_le_one.trans hT)))
    ((affine_error (by positivity) (by linarith) hg hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hD.le))

end PDEWeak.LLZAssembly
