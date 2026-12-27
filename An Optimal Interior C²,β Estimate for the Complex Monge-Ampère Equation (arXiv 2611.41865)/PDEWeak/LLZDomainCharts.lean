import PDEWeak.LLZApplication
import PDEWeak.LLZScale
import PDEWeak.FrozenBoundary

/-!
# Transfer of interior estimates to open sets

The normalized potential on a chart has the very same second derivative
as the potential in the original variables. The chart estimate bounds
nearby pairs directly. The supremum of the Hessian controls all other
pairs without using a diameter bound or assuming connectedness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Metric Set TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β K m L U C a : ℝ}
local notation "X" => ComplexModel n

/-- The unit-ball estimate used for localization. -/
def UnitEstimate (n : ℕ) (α β : ℝ) : Prop :=
  ∀ K m M L U : ℝ, 0 < K → 0 < m → 0 ≤ L → 0 ≤ U →
    ∃ C : ℝ, 0 < C ∧ ∀ u f : ComplexModel n → ℝ, BTSolution (interiorBall 0) u f →
      (∀ z ∈ ball (0:ComplexModel n) 2, |u z| + ‖fderiv ℝ u z‖ ≤ U) →
      GradientBound u (ball 0 2) α K →
      (∀ z ∈ ball (0:ComplexModel n) 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball (0:ComplexModel n) 2, ∀ y ∈ ball (0:ComplexModel n) 2, |f x - f y| ≤ L * dist y x ^ β) →
      C2BetaBound u (ball 0 1) β C

theorem unit_of_llz (hβ : 0 < β) (hα : 1-β/((n:ℝ)*(2+β)-1) < α) (hα1 : α < 1)
    (llz : LiLiZhangInterior (0:X) β) : UnitEstimate n α β := by
  intro K m M L U hK hm hL hU
  obtain ⟨C,hC,h⟩ := llz α hα hα1 K m M L U hK hm hL hU
  refine ⟨5*U+2*C, by positivity, ?_⟩
  intro u f hsol hu hg hf hh
  have hs : ball (0:X) (3/2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  obtain ⟨hd,hess⟩ := h u f (hsol.restrict hs) (fun x hx => hu x (hs hx))
    ⟨fun x hx => hg.diff _ (hs hx), fun x hx y hy => hg.holder _ (hs hx) _ (hs hy)⟩
    (fun x hx => hf x (hs hx)) (fun x hx y hy => hh x (hs hx) y (hs hy))
  exact c2beta_of_seminorm hβ hU hC
    (fun x hx => hu x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hx)) hd hess

theorem unit_of_approx (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (approx : LLZApproximation (0:X) β) :
    UnitEstimate n α β :=
  fun _ _ M _ _ hK hm hL hU =>
    interior_c2beta_of_approx 0 hn hα hα1 hβ hβ1 hK hm M hL hU approx

namespace Domain
variable {u : ComplexModel n → ℝ} {p x : ComplexModel n}

theorem zoom_size (ha : 0 < a)
    (h : |u (p+a • x)| + ‖fderiv ℝ u (p+a • x)‖ ≤ U)
    (hd : DifferentiableAt ℝ u (p+a • x)) :
    |zoom p a u x| + ‖fderiv ℝ (zoom p a u) x‖ ≤ (a^2)⁻¹ * U + a⁻¹ * U := by
  rw [(zoom_derivative ha hd).2, norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    zoom,abs_mul,abs_of_pos (by positivity : 0 < (a^2)⁻¹)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (norm_nonneg _)).trans h) (by positivity))
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans h) (by positivity))

theorem from_chart (ha : 0 < a) (hc : C2BetaBound (zoom p a u) (ball 0 1) β C) :
    ContDiffAt ℝ 2 u p ∧ ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ C ∧
    ∀ q : X, dist q p < a → ‖fderiv ℝ (fderiv ℝ u) q - fderiv ℝ (fderiv ℝ u) p‖ ≤
      C * (a⁻¹)^β * dist q p ^ β := by
  have h0 : (0:X) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : fderiv ℝ (fderiv ℝ (zoom p a u)) 0 = fderiv ℝ (fderiv ℝ u) p := by
    rw [real_hessian_zoom _ ha,smul_zero,add_zero]
  refine ⟨?_,?_,?_⟩
  · have ht : ContDiffAt ℝ 2 (zoom p a u) (a⁻¹ • (p-p)) := by
      rw [sub_self,smul_zero]
      exact hc.smooth.contDiffAt (isOpen_ball.mem_nhds h0)
    have hv : ContDiffAt ℝ 2 (fun z => a^2 * zoom p a u (a⁻¹ • (z-p))) p :=
      contDiffAt_const.mul (ht.comp p (g := zoom p a u) (f := fun z => a⁻¹ • (z-p))
        (show ContDiffAt ℝ 2 (fun z => a⁻¹ • (z-p)) p by fun_prop))
    simpa only [zoom,smul_inv_smul₀ ha.ne', add_sub_cancel,
      mul_inv_cancel_left₀ (sq_pos_of_pos ha).ne'] using hv
  · rw [← he]
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))).trans (hc.size _ h0)
  intro q hq
  have hq' : a⁻¹ • (q-p) ∈ ball (0:X) 1 := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_lt_iff₀ ha,← dist_eq_norm,mul_one]
    exact hq
  have h := hc.holder _ h0 _ hq'
  rw [he,real_hessian_zoom _ ha,smul_inv_smul₀ ha.ne',add_sub_cancel,
    dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,← dist_eq_norm,
    Real.mul_rpow (inv_pos.mpr ha).le dist_nonneg,← mul_assoc] at h
  exact h

end Domain
end PDEWeak
