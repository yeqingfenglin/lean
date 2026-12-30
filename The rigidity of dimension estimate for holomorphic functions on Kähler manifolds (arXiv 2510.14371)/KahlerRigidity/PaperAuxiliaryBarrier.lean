import KahlerRigidity.PaperAuxiliarySlices

/-!
# The polynomial barrier on the unit ball

The proof of Lemma 2.9 multiplies by the polynomial one minus the
squared radius. A negative interior minimum is impossible for a slice
whose real Laplacian is strictly negative.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff

namespace KahlerRigidity

namespace PaperMixed
open InnerProductSpace CheegerColding.MixedLimit
open scoped Laplacian

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin q) ℝ

open PoincareMT.ConjugateVariation

/-- The multiplier used in the proof of Lemma 2.9. -/
def barrier (p q : ℕ) : MvPolynomial (Fin p ⊕ Fin q) ℂ :=
  1 - ∑ i : Fin q, X (.inr i)^2

theorem barrier_degree (p q : ℕ) : (barrier p q).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_)
  exact (totalDegree_X_pow _ _).le

theorem eval_barrier (z : V) (y : Y) :
    mixedEval z y (barrier p q) = ((1 - ‖y‖^2 : ℝ) : ℂ) := by
  rw [barrier,map_sub,map_one,map_sum,EuclideanSpace.norm_sq_eq]
  simp [mixedEval,Real.norm_eq_abs]

theorem first_barrier (i : Fin q) :
    pderiv (.inr i) (barrier p q) = -(2 * X (.inr i)) := by
  rw [barrier,map_sub,pderiv_one,map_sum,zero_sub]
  simp [Pi.single_apply,mul_ite]

theorem lap_barrier (p q : ℕ) :
    lap (realVariables p q) (barrier p q) = -((q:ℕ) * 2) := by
  rw [lap,realVariables,Finset.sum_map]
  have h2 (i : Fin q) : pderiv (.inr i) (2 : MvPolynomial (Fin p ⊕ Fin q) ℂ) = 0 := by
    rw [show (2:MvPolynomial (Fin p ⊕ Fin q) ℂ) = 1+1 by norm_num,map_add,pderiv_one,add_zero]
  simp [first_barrier,h2]

theorem real_deriv (P : Q) (z : V) (x : Y) (i : Fin q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (mixedEval z (x+s • e i) P).re)
      (mixedEval z (x+t • e i) (pderiv (.inr i) P)).re t := by
  simp_rw [eval_coords,coords_axis]
  have hd := axis_deriv (coords z x) (.inr i) 1 P t
  rw [one_mul] at hd
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd

theorem lap_at_min (P : Q) (z : V) (x : Y)
    (h : IsLocalMin (fun y => (mixedEval z y P).re) x) :
    0 ≤ (mixedEval z x (lap (realVariables p q) P)).re := by
  rw [lap,realVariables,Finset.sum_map,map_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  let u := fun s : ℝ => (mixedEval z (x+s • e i) P).re
  have ht : Tendsto (fun s : ℝ => x+s • e i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x+s • e i) by fun_prop).tendsto 0
  have hm : IsLocalMin u 0 := by
    filter_upwards [ht.eventually h] with s hs
    simpa only [u,zero_smul,add_zero] using hs
  have hn := deriv_deriv_nonneg_of_isLocalMin hm (real_deriv P z x i 0).continuousAt
  have he : deriv u = fun s => (mixedEval z (x+s • e i) (pderiv (.inr i) P)).re :=
    funext fun s => (real_deriv P z x i s).deriv
  rw [he,(real_deriv (pderiv (.inr i) P) z x i 0).deriv,zero_smul,add_zero] at hn
  exact hn

end PaperMixed

end KahlerRigidity
