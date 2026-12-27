import PDEWeak.Charts
import InteriorCMA.FromPsh
import InteriorCMA.GreenLocal

/-!
# Boundary values for the equation with frozen density

On each closed ball of radius r at most 1/4 about a point of B₁, take
the Green regularization at scale r². Submean and the first-order
Taylor estimate control the displacement of the boundary values. A
fixed change of scale around each point gives the real Hessian bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {o p x : ComplexModel n} {u f : ComplexModel n → ℝ}
  {r η D : ℝ}

private theorem frozen_interior (hp : p ∈ ball o 1) (hr1 : r ≤ 1/4)
    (hx : x ∈ closedBall p r) : closedBall x (1/4) ⊆ ball o (3/2) := by
  intro y hy
  apply mem_ball.mpr
  linarith [mem_ball.mp hp, mem_closedBall.mp hx, mem_closedBall.mp hy,
    dist_triangle y x o, dist_triangle x p o]

/-- The boundary error at scale r² is nonnegative and at most D r^(2+2η).
The estimate holds throughout the closed ball. -/
theorem frozen_boundary (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (grad : GradientBound u (ball o (3/2)) η D) (hη : 0 < η)
    (hD : 0 < D) (hp : p ∈ ball o 1) (hr : 0 < r) (hr1 : r ≤ 1/4) :
    ∀ x ∈ closedBall p r, 0 ≤ green u (r^2) x - u x ∧
      green u (r^2) x - u x ≤ D * (r^2 : ℝ) ^ (1+η) := by
  intro x hx
  have ht : r^2 ≤ 1/4 := by nlinarith
  have hi : closedBall x (r^2) ⊆ ball o (3/2) :=
    (closedBall_subset_closedBall ht).trans (frozen_interior hp hr1 hx)
  constructor
  · refine sub_nonneg.mpr (green_lower (sq_pos_of_pos hr) (radial_integrable hu x _) ?_)
    intro s hst
    apply psh_submean_every_ball (o := o) hs.equation.1.1 x s hst.1
    exact (closedBall_subset_closedBall hst.2.le).trans
      (hi.trans (ball_subset_ball (by norm_num)))
  · exact green_taylor_upper hu (sq_pos_of_pos hr) hD.le hη.le
      (fun y hy => grad.diff _ (hi hy))
      (fun y hy => grad.holder _ (hi (mem_closedBall_self (sq_nonneg r))) _ (hi hy))

/-- Both derivatives of the affine dilation cancel the quadratic
normalization. This identity holds for the real Fréchet Hessian. -/
theorem real_hessian_zoom (u : ComplexModel n → ℝ) {a : ℝ} (ha : 0 < a)
    (p x : ComplexModel n) :
    fderiv ℝ (fderiv ℝ (zoom p a u)) x = fderiv ℝ (fderiv ℝ u) (p + a • x) := by
  have hd : fderiv ℝ (zoom p a u) = a⁻¹ • (fun y => fderiv ℝ u (p + a • y)) := by
    change fderiv ℝ ((a^2)⁻¹ • (fun y => u (p+a • y))) = _
    rw [fderiv_const_smul_field]
    funext y
    simp only [Pi.smul_apply]
    rw [fderiv_comp_smul (f := fun z => u (p+z)), fderiv_comp_add_left,
      smul_smul, show (a^2)⁻¹ * a = a⁻¹ by field_simp]
  have hsm : fderiv ℝ (fderiv ℝ (zoom p a u)) x =
      a⁻¹ • fderiv ℝ (fun y => fderiv ℝ u (p+a • y)) x := by
    rw [hd]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fun y => fderiv ℝ u (p+a • y)) a⁻¹) x
  rw [hsm,
    fderiv_comp_smul (f := fun z => fderiv ℝ u (p+z)), fderiv_comp_add_left,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

private theorem zoom_smooth_center {a : ℝ} (ha : 0 < a)
    (h : ContDiffAt ℝ 2 (zoom x a u) 0) : ContDiffAt ℝ 2 u x := by
  let F := fun z : ComplexModel n => a⁻¹ • (z-x)
  have hF : ContDiffAt ℝ 2 F x := by unfold F; fun_prop
  have h0 : F x = 0 := by simp [F]
  have h' : ContDiffAt ℝ 2 (zoom x a u) (F x) := h0.symm ▸ h
  have he : u = fun z => a^2 * (zoom x a u ∘ F) z := by
    funext z
    simp only [Function.comp_apply, F, zoom, smul_inv_smul₀ ha.ne', add_sub_cancel,
      mul_inv_cancel_left₀ (pow_ne_zero 2 ha.ne')]
  rw [he]
  exact contDiffAt_const.mul (h'.comp x hF)

/-- The twice differentiable boundary data have real Hessian bounded by
10(2n+1) D (r²)^(η−1). The prefactor is uniform in η. -/
theorem frozen_boundary_hessian (hu : Continuous u)
    (grad : GradientBound u (ball o (3/2)) η D) (hη : 0 < η) (hη1 : η < 1)
    (hD : 0 < D) (hp : p ∈ ball o 1) (hr : 0 < r) (hr1 : r ≤ 1/4) :
    ∀ x ∈ closedBall p r, ContDiffAt ℝ 2 (green u (r^2)) x ∧
      ‖fderiv ℝ (fderiv ℝ (green u (r^2))) x‖ ≤
        10 * (2 * (n:ℝ) + 1) * D * (r^2 : ℝ) ^ (η-1) := by
  intro x hx
  let a : ℝ := 1/8
  have ha : 0 < a := by norm_num [a]
  have hi : ball x (a*2) ⊆ ball o (3/2) := by
    rw [show a*2 = 1/4 by norm_num [a]]
    exact ball_subset_closedBall.trans (frozen_interior hp hr1 hx)
  have hg : GradientBound u (ball x (a*2)) η D :=
    ⟨fun y hy => grad.diff _ (hi hy), fun y hy z hz => grad.holder _ (hi hy) _ (hi hz)⟩
  have hzoom := GradientBound.zoom ha hg
  have hsm := green_real_smoothing (u := zoom x a u) (by unfold zoom; fun_prop)
    hzoom hη.le (by positivity)
    (fun _ ht ht1 _ hz => hzoom.green_smooth hη ht ht1 (ball_subset_closedBall hz))
  let t := r^2/a
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ ha]
    unfold a
    nlinarith
  have hat : a*t = r^2 := mul_div_cancel₀ _ ha.ne'
  have he : green (zoom x a u) t = zoom x a (green u (r^2)) := by
    funext y
    rw [green_zoom u x y ha t, hat]
    rfl
  obtain ⟨hc, hbound⟩ := hsm t ht ht1 0 (mem_closedBall_self (by norm_num))
  rw [he] at hc hbound
  refine ⟨zoom_smooth_center ha hc, ?_⟩
  have hd : (Module.finrank ℝ (ComplexModel n):ℝ) = 2 * (n:ℝ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  rw [real_hessian_zoom _ ha, smul_zero, add_zero, hd,
    show -(1-η) = η-1 by ring] at hbound
  have hb : (5/2:ℝ)^η ≤ 5/2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5/2) hη1.le).trans_eq
      (Real.rpow_one _)
  refine hbound.trans ?_
  conv_rhs => rw [← hat, Real.mul_rpow ha.le ht.le]
  calc
    _ ≤ 4 * (a ^ (η-1) * D) * (5/2) * (2 * (n:ℝ) + 1) * t ^ (η-1) := by
      gcongr
    _ = _ := by ring

end PDEWeak
