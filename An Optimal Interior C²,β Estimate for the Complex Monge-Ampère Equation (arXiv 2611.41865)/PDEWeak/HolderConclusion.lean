import PDEWeak.Estimates

/-!
# Reduction of Theorem 1.1 to the high-exponent estimate

Li, Li and Zhang, arXiv:1705.08634, Theorem 1.2 uses an open interval
of gradient exponents. We isolate its restriction to two concentric
balls as a proposition. Only C² regularity and a bound on the Hölder
seminorm of the real Hessian are requested there. The proof of this
proposition is completed in PDEWeak.LiLiZhang.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}
  {α β K L m U C : ℝ}
local notation "X" => ComplexModel n

/-- A uniform bound on the potential, the first two real derivatives
and the β-Hölder seminorm of the second derivative. -/
structure C2BetaBound (u : X → ℝ) (s : Set X) (β C : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u s
  size : ∀ x ∈ s, |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C
  holder : ∀ x ∈ s, ∀ y ∈ s,
    ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * dist y x ^ β

/-- The high-exponent interior estimate in the form used by the reduction.
The constant is fixed before the equation and its solution. -/
def LiLiZhangInterior (o : X) (β : ℝ) : Prop :=
  ∀ η : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η → η < 1 →
  ∀ D m M L U : ℝ, 0 < D → 0 < m → 0 ≤ L → 0 ≤ U →
  ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ,
    BTSolution ⟨ball o (3/2),isOpen_ball⟩ u f →
    (∀ x ∈ ball o (3/2), |u x| + ‖fderiv ℝ u x‖ ≤ U) →
    GradientBound u (ball o (3/2)) η D →
    (∀ z ∈ ball o (3/2), m ≤ f z ∧ f z ≤ M) →
    (∀ x ∈ ball o (3/2), ∀ y ∈ ball o (3/2), |f x - f y| ≤ L * dist y x ^ β) →
    ContDiffOn ℝ 2 u (ball o 1) ∧
      ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * dist y x ^ β

/-- Recover the Hessian at the centre from increments of the first
derivative on segments of length 1/2. -/
theorem c2beta_of_seminorm (hβ : 0 < β) (hU : 0 ≤ U) (hC : 0 < C)
    (hsize : ∀ x ∈ ball o 1, |u x| + ‖fderiv ℝ u x‖ ≤ U)
    (hu : ContDiffOn ℝ 2 u (ball o 1))
    (hh : ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * dist y x ^ β) :
    C2BetaBound u (ball o 1) β (5*U + 2*C) := by
  let g := fderiv ℝ u
  have ho : o ∈ ball o 1 := mem_ball_self zero_lt_one
  have hb (y : X) (hy : y ∈ ball o 1) : ‖fderiv ℝ g y - fderiv ℝ g o‖ ≤ C :=
    (hh _ ho _ hy).trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one dist_nonneg (mem_ball.mp hy).le hβ.le))
  have hg (x : X) (hx : x ∈ ball o 1) : ‖g x‖ ≤ U :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hsize x hx)
  have hc : ‖fderiv ℝ g o‖ ≤ 4*U + C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hx : o + (1/2:ℝ) • v ∈ ball o 1 := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hd (y : X) (hy : y ∈ ball o 1) : DifferentiableAt ℝ g y :=
      ((hu.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have ht := (convex_ball o 1).norm_image_sub_le_of_norm_fderiv_le' hd hb ho hx
    have hy := (norm_sub_le _ _).trans (add_le_add (hg _ hx) (hg _ ho))
    rw [add_sub_cancel_left,norm_smul,hv,Real.norm_of_nonneg (by norm_num)] at ht
    have hl := norm_le_norm_sub_add (fderiv ℝ g o ((1/2:ℝ) • v)) (g (o + (1/2:ℝ) • v) - g o)
    rw [norm_sub_rev] at hl
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by norm_num)] at hl
    rw [map_smul] at ht
    linarith only [hl,ht,hy]
  refine ⟨hu,?_,?_⟩
  · intro x hx
    have hess := (norm_le_norm_sub_add (fderiv ℝ g x) (fderiv ℝ g o)).trans
      (add_le_add (hb x hx) hc)
    change |u x| + ‖fderiv ℝ u x‖ + ‖fderiv ℝ g x‖ ≤ _
    linarith only [hess,hsize x hx]
  intro x hx y hy
  exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Theorem 1.1 conditional solely on the high-exponent interior result.
The equation is restricted from B₂ to B₃/₂ before applying it. -/
theorem interior_c2beta_of_li_li_zhang (o : X)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (llz : LiLiZhangInterior o β) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| + ‖fderiv ℝ u z‖ ≤ U) →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      C2BetaBound u (ball o 1) β C := by
  obtain ⟨η,D,hη,hη1,hD,h⟩ := holder_from_BT o hn hα hα1 hβ hβ1 hK hm M hL
  obtain ⟨C,hC,hest⟩ := llz η hη hη1 D m M L U hD hm hL hU
  refine ⟨5*U + 2*C, by positivity, ?_⟩
  intro u f hs hb grad hv hh
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  obtain ⟨hu,hess⟩ := hest u f (hs.restrict hi) (fun x hx => hb x (hi hx))
    (h u f hs grad hv hh) (fun x hx => hv x (hi hx))
    (fun x hx y hy => hh x (hi hx) y (hi hy))
  exact c2beta_of_seminorm hβ hU hC
    (fun x hx => hb x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hx)) hu hess

end PDEWeak
