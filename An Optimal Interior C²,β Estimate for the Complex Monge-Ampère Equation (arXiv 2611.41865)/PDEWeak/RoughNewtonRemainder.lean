import PDEWeak.RoughNewtonSplit
import PDEWeak.RoughNewtonHarmonic

/-!
# The harmonic part of the Newton representation

The fixed mollification of u and the fixed regularization of its Newton
potential have the same Laplacian on the ball of radius 5/4. The bound
of the Newton potential there and the original upper bound of |u|
give a uniform interior Hessian estimate for their difference.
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

theorem cap_laplacian (hn : 2 ≤ n) (hs : 0 < s)
    (hx : x ∈ ball o (5/4)) (w : X → ℝ) :
    conv (Δ (cap (regular s))) (mask o w) x =
      conv (averageKernel s) (mask o w) x := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ball o (3/2)
  · have he := cap_near (regular s) (diff_near hx hy)
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,regular_lap hn hs]
    rfl
  simp [mask_zero w hy]

theorem remainder_smooth (hn : 2 ≤ n) (hu : Continuous u)
    (hw : Integrable (mask o w) volume) : ContDiff ℝ ∞ (remainder o u w) :=
  (smooth_conv (average_compact (by norm_num : (0:ℝ) < 1/8))
    (average_smooth _) hu.locallyIntegrable).sub
    (smooth_conv (cap_compact _) (cap_smooth (regular_smooth hn (by norm_num)))
      hw.locallyIntegrable)

theorem Represents.remainder_harmonic (h : Represents o u w) (hn : 2 ≤ n) (hu : Continuous u)
    (hw : Integrable (mask o w) volume) (hx : x ∈ ball o (5/4)) :
    Δ (remainder o u w) x = 0 := by
  have hs : (0:ℝ) < 1/8 := by norm_num
  have hA := average_smooth (n := n) (1/8)
  have hP := cap_smooth (regular_smooth hn hs)
  have hd := contDiff_infty.mp
    (smooth_conv (average_compact hs) hA hu.locallyIntegrable) 2
  have hd' := contDiff_infty.mp
    (smooth_conv (cap_compact _) hP hw.locallyIntegrable) 2
  rw [remainder,hd.contDiffAt.laplacian_sub hd'.contDiffAt,
    lap_conv (average_compact hs) hA hu.locallyIntegrable,
    lap_conv (cap_compact _) hP hw.locallyIntegrable,
    cap_laplacian hn hs hx, h.test_kernel hx hA (average_support hs),sub_self]

end PDEWeak.RoughNewton
