import PDEWeak.LLZEndpointDeterminant
import PDEWeak.HolderConclusion
import PDEWeak.ClassicalEquation

/-!
# Equation and uniform Hessian bound on the larger ball

Once the solution is twice continuously differentiable, it tests itself
from both sides. The initial Hölder bound on the Hessian and the gradient
bound at macroscopic scales give an absolute bound on the Hessian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Metric Set Filter InteriorCMA
open scoped Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.Endpoint

variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ}
  {β γ m L U D B : ℝ}
local notation "X" => ComplexModel n

def Seminorm (u : X → ℝ) (o : X) (s γ D : ℝ) : Prop :=
  ∀ x ∈ ball o s, ∀ y ∈ ball o s,
    ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ D * dist y x ^ γ

structure Equation (u : X → ℝ) (o : X) (β m L U B : ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u (ball o (9/8))
  bound : ∀ x ∈ ball o (9/8), |u x| ≤ U
  hessian : ∀ x ∈ ball o (9/8), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ B
  positive : ∀ x ∈ ball o (9/8), (complexPart (fderiv ℝ (fderiv ℝ u) x)).PosSemidef
  lower : ∀ x ∈ ball o (9/8), m ≤ density (fderiv ℝ (fderiv ℝ u) x)
  holder : ∀ x ∈ ball o (9/8), ∀ y ∈ ball o (9/8),
    |density (fderiv ℝ (fderiv ℝ u) y) - density (fderiv ℝ (fderiv ℝ u) x)| ≤ L * dist y x ^ β

private theorem continuous_of_holder {x : X} (hx : x ∈ ball o (9/8)) (hβ : 0 < β)
    (hf : ∀ y ∈ ball o (9/8), |f x-f y| ≤ L * dist y x ^ β) : ContinuousAt f x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun y => L * dist y x ^ β) :=
    continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp
      (continuous_id.dist continuous_const))
  have hε' : L * dist x x ^ β < ε := by
    simpa [Real.zero_rpow hβ.ne'] using hε
  filter_upwards [isOpen_ball.mem_nhds hx,(hc.tendsto x).eventually (gt_mem_nhds hε')] with y hy h
  rw [dist_comm,Real.dist_eq]
  exact (hf y hy).trans_lt h

theorem equation_of_BT (hn : 0 < n) (hβ : 0 < β) (hγ : 0 < γ) (hm : 0 < m)
    (hU : 0 ≤ U) (hD : 0 < D)
    (h : BTSolution ⟨ball o (9/8),isOpen_ball⟩ u f)
    (hsize : ∀ x ∈ ball o (9/8), |u x| + ‖fderiv ℝ u x‖ ≤ U)
    (hmin : ∀ x ∈ ball o (9/8), m ≤ f x)
    (hf : ∀ x ∈ ball o (9/8), ∀ y ∈ ball o (9/8), |f x-f y| ≤ L * dist y x ^ β)
    (hu : ContDiffOn ℝ 2 u (ball o (9/8))) (hh : Seminorm u o (9/8) γ D) :
    Equation u o β m L U (5*U + 2*D + D*(9/8:ℝ)^γ) := by
  have ht : ∀ x ∈ ball o (9/8), (complexPart (fderiv ℝ (fderiv ℝ u) x)).PosSemidef ∧
      density (fderiv ℝ (fderiv ℝ u) x) = f x := by
    intro x hx
    have hd := hu.contDiffAt (isOpen_ball.mem_nhds hx)
    have hc := continuous_of_holder hx hβ (hf x hx)
    obtain ⟨hp,he⟩ := h.classical_at hn hu.continuousOn hx hd hc (hm.trans_le (hmin x hx))
    unfold density
    rw [complexPart_eq]
    exact ⟨hp.posSemidef,he⟩
  refine ⟨hu,fun x hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (hsize x hx),
    ?_,fun x hx => (ht x hx).1,?_,?_⟩
  · have hs : ball o 1 ⊆ ball o (9/8) := ball_subset_ball (by norm_num)
    have h₁ := c2beta_of_seminorm hγ hU hD (fun x hx => hsize x (hs hx)) (hu.mono hs)
      (fun x hx y hy => hh x (hs hx) y (hs hy))
    have hcent : ‖fderiv ℝ (fderiv ℝ u) o‖ ≤ 5*U+2*D :=
      (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))).trans
        (h₁.size o (mem_ball_self zero_lt_one))
    intro x hx
    have hdiff := (hh o (mem_ball_self (by norm_num)) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le hγ.le) hD.le)
    rw [add_comm]
    exact (norm_le_norm_sub_add (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) o)).trans (add_le_add hdiff hcent)
  · intro x hx
    rw [(ht x hx).2]
    exact hmin x hx
  intro x hx y hy
  rw [(ht x hx).2, (ht y hy).2, abs_sub_comm]
  exact hf x hx y hy

end PDEWeak.Endpoint
