import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Radial comparison for small excess

In dimension m+1, the inverse power with exponent m-1 is harmonic
in the flat model. Raising the exponent to m absorbs a small negative
Ricci lower bound. A positive quadratic term supplies a strict trace.
-/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology ContDiff
namespace CheegerColding

def radialProfile (j : ℕ) (R B t : ℝ) : ℝ :=
  2 * B * R^(j+2) / t^j + B * t^2

namespace radialProfile

variable {j m : ℕ} {R B t k : ℝ}

theorem smooth (j : ℕ) (R B : ℝ) :
    ContDiffOn ℝ ∞ (radialProfile j R B) (Ioi 0) := by
  intro x hx
  have hp : x ≠ 0 := (show 0 < x from hx).ne'
  unfold radialProfile
  exact ((contDiffAt_const.div (g := fun r : ℝ => r^j) (contDiffAt_id.pow j) (pow_ne_zero j hp)).add
    (contDiffAt_const.mul (contDiffAt_id.pow 2))).contDiffWithinAt

private theorem inv_deriv (j : ℕ) (C : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => C / x^j) (-((j : ℝ)*C) / t^(j+1)) t := by
  have h := (hasDerivAt_const t C).div ((hasDerivAt_id' t).pow j) (pow_ne_zero j ht.ne')
  have ha : HasDerivAt (fun x : ℝ => C / x^j)
      ((0 * t^j - C * (↑j * t^(j-1) * 1)) / (t^j)^2) t := h
  rw [show -((j:ℝ)*C) / t^(j+1) =
      (0 * t^j - C * (↑j * t^(j-1) * 1)) / (t^j)^2 by
    cases j with
    | zero => simp
    | succ j =>
      simp only [pow_succ, Nat.succ_sub_one]
      field_simp
      ring]
  exact ha

theorem first (j : ℕ) (R B : ℝ) (ht : 0 < t) :
    deriv (radialProfile j R B) t =
      -((j:ℝ)*(2*B*R^(j+2))) / t^(j+1) + 2*B*t := by
  have h := (inv_deriv j (2*B*R^(j+2)) ht).add (((hasDerivAt_id' t).pow 2).const_mul B)
  convert h.deriv using 1
  · rfl
  · push_cast; ring

theorem second (j : ℕ) (R B : ℝ) (ht : 0 < t) :
    deriv (deriv (radialProfile j R B)) t =
      ((j:ℝ)+1)*j*(2*B*R^(j+2)) / t^(j+2) + 2*B := by
  have he : deriv (radialProfile j R B) =ᶠ[𝓝 t] fun x =>
      -((j:ℝ)*(2*B*R^(j+2))) / x^(j+1) + 2*B*x := by
    filter_upwards [lt_mem_nhds ht] with x hx using first j R B hx
  rw [he.deriv.self_of_nhds]
  have h := (inv_deriv (j+1) (-((j:ℝ)*(2*B*R^(j+2)))) ht).add
    ((hasDerivAt_id' t).const_mul (2*B))
  convert h.deriv using 1
  · rfl
  · push_cast; ring

theorem slope_neg (hj : 0 < j) (hb : 0 < B) (ht : 0 < t) (hr : t < R) :
    deriv (radialProfile j R B) t < 0 := by
  have h₁ : t^(j+2) < (j:ℝ)*R^(j+2) :=
    (pow_lt_pow_left₀ hr ht.le (by omega : j+2 ≠ 0)).trans_le
      (le_mul_of_one_le_left (by have := ht.trans hr; positivity) (by exact_mod_cast hj))
  rw [first _ _ _ ht,neg_div,add_comm,← sub_eq_add_neg,sub_neg,lt_div_iff₀ (by positivity)]
  rw [pow_succ t (j+1)] at h₁
  linarith only [mul_lt_mul_of_pos_left h₁ hb]

theorem strictAnti (hj : 0 < j) (hb : 0 < B) :
    StrictAntiOn (radialProfile j R B) (Ioc 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((smooth j R B).continuousOn.mono Ioc_subset_Ioi_self)
  rw [interior_Ioc]
  exact fun x hx => slope_neg hj hb hx.1 hx.2

theorem trace (hj : 0 < j) (hb : 0 < B) (ht : 0 < t) (hr : t < R)
    (hk : 0 ≤ k) (hdim : (m:ℝ) + m*k*R ≤ (j:ℝ)+1) :
    2*((m:ℝ)+1)*B ≤ deriv (radialProfile j R B) t * ((m:ℝ)/t + m*k) +
      deriv (deriv (radialProfile j R B)) t := by
  have hR := ht.trans hr
  have h : 0 ≤ (j:ℝ)+1-m-m*k*t := by
    linarith only [hdim, mul_le_mul_of_nonneg_left hr.le (show 0 ≤ (m:ℝ)*k by positivity)]
  rw [first _ _ _ ht, second _ _ _ ht]
  apply sub_nonneg.mp
  suffices he : 0 ≤
    (j:ℝ)*(2*B*R^(j+2)) / t^(j+2) * (j+1-(m:ℝ)-m*k*t) + 2*B*t*m*k by
    convert he using 1
    simp only [pow_succ]
    field_simp
    ring
  positivity

end radialProfile
end CheegerColding
