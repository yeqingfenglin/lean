import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Euclidean cone distances

Realize two radii in a plane with prescribed included angle. The
triangle inequality uses monotonicity in that angle and also covers
two consecutive angles whose sum exceeds π.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {r s t a b c : ℝ}

def coneDistance (r s a : ℝ) := Real.sqrt (r^2+s^2-2*r*s*cos a)

theorem coneDistance_nonneg (r s a : ℝ) : 0 ≤ coneDistance r s a := Real.sqrt_nonneg _

private def polar (r a : ℝ) : ℂ := ⟨r*cos a,r*sin a⟩

private theorem polar_dist_sq (r s a b : ℝ) :
    dist (polar r a) (polar s b) ^ 2 = r^2+s^2-2*r*s*cos (a-b) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,cos_sub]
  dsimp only [polar]
  linarith only [congrArg (fun z => r^2*z) (sin_sq_add_cos_sq a),
    congrArg (fun z => s^2*z) (sin_sq_add_cos_sq b)]

theorem coneDistance_sq (r s a : ℝ) :
    coneDistance r s a ^ 2 = r^2+s^2-2*r*s*cos a := by
  have he := polar_dist_sq r s a 0
  rw [sub_zero] at he
  exact Real.sq_sqrt (he ▸ sq_nonneg _)

private theorem polar_dist (r s a b : ℝ) :
    dist (polar r a) (polar s b) = coneDistance r s (a-b) :=
  (sq_eq_sq₀ dist_nonneg (coneDistance_nonneg _ _ _)).mp
    ((polar_dist_sq r s a b).trans (coneDistance_sq _ _ _).symm)

theorem coneDistance_comm (r s a : ℝ) : coneDistance r s a = coneDistance s r a := by
  unfold coneDistance
  congr 1
  ring

@[simp] theorem coneDistance_zero (r s : ℝ) : coneDistance r s 0 = |r-s| := by
  rw [coneDistance,cos_zero,show r^2+s^2-2*r*s*1 = (r-s)^2 by ring,sqrt_sq_eq_abs]

@[simp] theorem coneDistance_zero_left (s a : ℝ) : coneDistance 0 s a = |s| := by
  simp [coneDistance,sqrt_sq_eq_abs]

@[simp] theorem coneDistance_zero_right (r a : ℝ) : coneDistance r 0 a = |r| := by
  rw [coneDistance_comm,coneDistance_zero_left]

theorem coneDistance_mono (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : b ≤ π)
    (hab : a ≤ b) : coneDistance r s a ≤ coneDistance r s b := by
  exact Real.sqrt_le_sqrt (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ha hb hab) (by positivity)) _)

theorem coneDistance_strict (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : b ≤ π)
    (hab : a < b) : coneDistance r s a < coneDistance r s b := by
  apply (sq_lt_sq₀ (coneDistance_nonneg _ _ _) (coneDistance_nonneg _ _ _)).mp
  rw [coneDistance_sq,coneDistance_sq]
  exact sub_lt_sub_left
    (mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi ha hb hab) (by positivity)) _

theorem coneDistance_triangle (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha' : a ≤ π) (hb : 0 ≤ b) (hb' : b ≤ π)
    (hc : 0 ≤ c) (hc' : c ≤ π) (h : c ≤ a+b) :
    coneDistance r t c ≤ coneDistance r s a + coneDistance s t b := by
  let u := min b (π-a)
  have hu : 0 ≤ u := le_min hb (sub_nonneg.mpr ha')
  have h₁ : c ≤ a+u := by
    unfold u
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith)
  have h₂ : a+u ≤ π := by linarith only [show u ≤ π-a from min_le_right _ _]
  have hp := dist_triangle (polar r a) (polar s 0) (polar t (-u))
  rw [polar_dist,polar_dist,polar_dist,sub_zero,zero_sub,neg_neg,sub_neg_eq_add] at hp
  exact (coneDistance_mono hr ht hc h₂ h₁).trans (hp.trans (add_le_add le_rfl
    (coneDistance_mono hs ht hu hb' (min_le_left _ _))))

end CheegerColding