import InteriorCMA.Endpoint
import InteriorCMA.LaplaceDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutoffs in the Newton representation

The cutoff of the source is supported in the ball of radius 3/2 and
equals one up to radius 11/8. This leaves room for all the inner tests.
A second cutoff on the kernel allows differentiation with no conditions
at infinity. It is identically one for all relevant differences x-y.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

def cutoff (o : X) : ContDiffBump o := ⟨11/8,23/16,by norm_num,by norm_num⟩

def mask (o : X) (v : X → ℝ) (y : X) := cutoff o y * v y

theorem mask_eq (v : X → ℝ) (hy : y ∈ closedBall o (11/8)) : mask o v y = v y := by
  rw [mask,(cutoff o).one_of_mem_closedBall hy,one_mul]

theorem mask_support (o : X) (v : X → ℝ) :
    Function.support (mask o v) ⊆ ball o (3/2) := by
  have h : Function.support (mask o v) ⊆ Function.support (cutoff o) :=
    fun y hy he => hy (by rw [mask,he,zero_mul])
  rw [(cutoff o).support_eq] at h
  exact h.trans (ball_subset_ball (by change (23:ℝ)/16 ≤ 3/2; norm_num))

theorem mask_zero (v : X → ℝ) (hy : y ∉ ball o (3/2)) : mask o v y = 0 :=
  by_contra fun h => hy (mask_support o v h)

theorem mask_bound {y : X} (hv : |v y| ≤ M) : |mask o v y| ≤ M := by
  rw [mask,abs_mul,abs_of_nonneg (cutoff o).nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff o).le_one).trans hv

theorem mask_cont (o : X) (hv : Continuous v) : Continuous (mask o v) :=
  (cutoff o).continuous.mul hv

theorem mask_data (hB : 0 ≤ B) (hw : MemLp w ∞ (volume.restrict (ball o (3/2))))
    (hb : ∀ᵐ y ∂volume.restrict (ball o (3/2)), 0 ≤ w y ∧ w y ≤ B) :
    Integrable (mask o w) volume ∧ ∀ᵐ y, |mask o w y| ≤ B := by
  let D := ball o (3/2)
  have hm : MeasurableSet D := measurableSet_ball
  have he : mask o w = fun y => cutoff o y * D.indicator w y := by
    funext y
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy,mask]
    rw [indicator_of_notMem hy,mask_zero w hy,mul_zero]
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (D.indicator w) volume :=
    (integrable_indicator_iff hm).mpr (hw.integrable (by simp))
  constructor
  · rw [he]
    exact hi.bdd_mul (cutoff o).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => show ‖cutoff o y‖ ≤ 1 from
        (Real.norm_of_nonneg (cutoff o).nonneg).trans_le (cutoff o).le_one)
  filter_upwards [(ae_restrict_iff' hm).mp hb] with y hy
  by_cases hy' : y ∈ D
  · exact mask_bound ((abs_of_nonneg (hy hy').1).trans_le (hy hy').2)
  rw [mask_zero w hy',abs_zero]
  exact hB

def outer (n : ℕ) : ContDiffBump (0 : ComplexModel n) := ⟨3,4,by norm_num,by norm_num⟩

def cap (p : X → ℝ) (y : X) := outer n y * p y

theorem cap_smooth (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (cap p) :=
  (outer n).contDiff.mul hp

theorem cap_compact (p : X → ℝ) : HasCompactSupport (cap p) :=
  (outer n).hasCompactSupport.mul_right

theorem cap_near (p : X → ℝ) (hy : ‖y‖ < 3) : cap p =ᶠ[𝓝 y] p := by
  have h : y ∈ ball (0:X) (outer n).rIn := mem_ball_zero_iff.mpr hy
  filter_upwards [(outer n).eventuallyEq_one_of_mem_ball h] with z hz
  change outer n z = 1 at hz
  rw [cap,hz,one_mul]

theorem diff_near (hx : x ∈ ball o (5/4)) (hy : y ∈ ball o (3/2)) : ‖x-y‖ < 3 := by
  rw [← dist_eq_norm]
  linarith [dist_triangle_right x y o, mem_ball.mp hx, mem_ball.mp hy]

theorem cap_conv (hx : x ∈ ball o (5/4)) (p v : X → ℝ) :
    conv (cap p) (mask o v) x = conv p (mask o v) x := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ball o (3/2)
  · rw [(cap_near p (diff_near hx hy)).eq_of_nhds]
  simp [mask_zero v hy]

end PDEWeak.RoughNewton
