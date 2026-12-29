import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A radial cutoff with a polynomial divergence

The derivative vanishes at the outer radius. The divergence of the
product of the cutoff and the radial vector field depends only on
the first two moments of distance.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {R r : ℝ}

def radialCap (R r : ℝ) : ℝ := max (R-r) 0 ^ 2

theorem radialCap_of_le (hr : r ≤ R) : radialCap R r = (R-r)^2 := by
  rw [radialCap,max_eq_left (sub_nonneg.mpr hr)]

theorem radialCap_of_ge (hr : R ≤ r) : radialCap R r = 0 := by
  rw [radialCap,max_eq_right (sub_nonpos.mpr hr)]
  norm_num

theorem radialCap_derivative (R r : ℝ) :
    HasDerivAt (radialCap R) (-2 * max (R-r) 0) r := by
  have hd (t : ℝ) : HasDerivAt (fun s => (R-s)^2) (-2*(R-t)) t := by
    have h := (hasDerivAt_id' t).const_sub R
    rw [show (fun s : ℝ => (R-s)^2) = (fun s => (R-s)*(R-s)) from funext fun _ => sq _,
      show -2*(R-t) = (-1:ℝ)*(R-t)+(R-t)*(-1) by ring]
    exact h.mul h
  rcases lt_trichotomy r R with h|h|h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact (hd r).congr_of_eventuallyEq ((eventually_lt_nhds h).mono
      fun _ ht => radialCap_of_le ht.le)
  · subst r
    rw [sub_self,max_self,mul_zero]
    have hl : HasDerivWithinAt (radialCap R) 0 (Iic R) R := by
      have ht := hd R
      rw [sub_self,mul_zero] at ht
      exact ht.hasDerivWithinAt.congr_of_mem (fun _ hr => radialCap_of_le hr) self_mem_Iic
    have hu : HasDerivWithinAt (radialCap R) 0 (Ici R) R :=
      (hasDerivAt_const R (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun _ hr => radialCap_of_ge hr) self_mem_Ici
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hl.union hu)
  · rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero]
    exact (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq ((eventually_gt_nhds h).mono
      fun _ ht => radialCap_of_ge ht.le)

theorem radialCap_C1 (R : ℝ) : ContDiff ℝ 1 (radialCap R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (radialCap_derivative R r).differentiableAt,?_⟩
  rw [show deriv (radialCap R) = fun r => -2 * max (R-r) 0 from
    funext fun r => (radialCap_derivative R r).deriv]
  fun_prop

def capDivergence (n : ℕ) (R r : ℝ) : ℝ :=
  n * radialCap R r - 2 * r * max (R-r) 0

theorem capDivergence_of_ge {n : ℕ} (hr : R ≤ r) : capDivergence n R r = 0 := by
  rw [capDivergence,radialCap_of_ge hr,max_eq_right (sub_nonpos.mpr hr)]
  ring

theorem capDivergence_of_le {n : ℕ} (hr : r ≤ R) :
    capDivergence n R r = n*R^2 - 2*((n:ℝ)+1)*R*r + ((n:ℝ)+2)*r^2 := by
  rw [capDivergence,radialCap_of_le hr,max_eq_left (sub_nonneg.mpr hr)]
  ring

theorem capDivergence_continuous (n : ℕ) (R : ℝ) : Continuous (capDivergence n R) := by
  unfold capDivergence radialCap
  fun_prop

end CheegerColding
