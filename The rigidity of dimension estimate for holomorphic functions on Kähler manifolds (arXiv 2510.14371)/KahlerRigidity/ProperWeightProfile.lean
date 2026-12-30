import KahlerRigidity.RichbergPatches

/-!
# Affine barriers for a logarithmic exhaustion

The convex increasing function t ↦ t + 1/(t+1) grows at most linearly.
A small upward translate of its tangent at j lies above the graph on
[j,j+1] and below it near the boundary of the wider band |t-j| < 4.
The displacements allow perturbations by a strictly plurisubharmonic
function which need only be bounded on this band.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter
open scoped Topology

namespace KahlerRigidity.Richberg.AffineBand

def profile (t : ℝ) : ℝ := t + 1 / (t+1)
def slope (j : ℝ) : ℝ := 1 - 1 / (j+1)^2
def scale (j : ℝ) : ℝ := (j+1)^2 * (j+2)
def line (j t : ℝ) : ℝ := profile j - slope j * j + slope j * t

variable {t j : ℝ}

theorem slope_nonneg (hj : 0 ≤ j) : 0 ≤ slope j := by
  unfold slope
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  nlinarith

theorem scale_bound (hj : 0 ≤ j) : 2 ≤ scale j := by
  unfold scale
  have h : 1 ≤ (j+1)^2 := by nlinarith
  exact (show (2:ℝ) = 1*2 by norm_num).le.trans
    (mul_le_mul h (by linarith) (by norm_num) (by positivity))

theorem scale_pos (hj : 0 ≤ j) : 0 < scale j :=
  (by norm_num : (0:ℝ) < 2).trans_le (scale_bound hj)

theorem line_gap (hj : 0 ≤ j) (ht : 0 ≤ t) :
    scale j * (profile t - line j t) = (t-j)^2*(j+2)/(t+1) := by
  unfold line profile slope scale
  field_simp
  ring

theorem upper (hj : 0 ≤ j) (ht : 0 ≤ t) {b : ℝ} (hb : scale j * b ≤ 2) :
    line j t + b ≤ profile t + 1 := by
  have h0 : 0 ≤ scale j * (profile t - line j t) := by
    rw [line_gap hj ht]
    positivity
  apply le_of_mul_le_mul_left _ (scale_pos hj)
  linarith only [scale_bound hj,h0,hb]

theorem outside (hj : 0 ≤ j) (ht : 0 ≤ t) (hd : |t-j| < 4) (ho : 3 ≤ |t-j|)
    {b : ℝ} (hb : scale j * b ≤ 2) :
    line j t + b ≤ profile t := by
  have hsq : 9 ≤ (t-j)^2 := by
    rw [← sq_abs]
    nlinarith
  have h : 2 ≤ scale j * (profile t - line j t) := by
    rw [line_gap hj ht, le_div_iff₀ (by positivity)]
    linarith only [(abs_lt.mp hd).2,hj,
      mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ j+2)]
  apply le_of_mul_le_mul_left _ (scale_pos hj)
  linarith only [h,hb]

theorem inside (hj : 0 ≤ j) (h₁ : j ≤ t) (h₂ : t ≤ j+1)
    {b : ℝ} (hb : 5/4 ≤ scale j * b) :
    1 < (8 * scale j) * (line j t + b - profile t) := by
  have ht := hj.trans h₁
  have hsq : (t-j)^2 ≤ t-j := by nlinarith
  have h : scale j * (profile t - line j t) ≤ 1 := by
    rw [line_gap hj ht, div_le_iff₀ (by positivity)]
    have hi := mul_le_mul_of_nonneg_left (show t-j ≤ 1 by linarith) (by positivity : 0 ≤ j+1)
    linarith only [hi,mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ j+2)]
  linarith only [h,hb]

end KahlerRigidity.Richberg.AffineBand
