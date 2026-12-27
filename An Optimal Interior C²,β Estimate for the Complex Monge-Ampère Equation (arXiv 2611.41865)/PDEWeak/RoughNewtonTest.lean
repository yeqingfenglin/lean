import PDEWeak.RoughNewtonDistribution
import PDEWeak.RoughNewtonConv

/-!
# Transferring the Laplacian to local kernels

For x in the ball of radius 5/4, a translated kernel of radius at most
1/8 lies where the source cutoff equals one. This is the local identity
used both for the harmonic remainder and for the difference of two
regularized Newton potentials.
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

theorem flip_lap (hp : ContDiff ℝ ∞ p) (x y : X) :
    Δ (fun z => p (x-z)) y = Δ p (x-y) := by
  have h := affine_laplacian hp (-1) x y
  simpa only [neg_one_smul,add_comm _ x,sub_eq_add_neg,neg_sq,one_pow,one_mul] using h

theorem kernel_inside (hx : x ∈ ball o (5/4)) (hy : x-y ∈ ball (0:X) (1/8)) :
    y ∈ ball o (11/8) := by
  have hd : dist y x < 1/8 := by rw [dist_comm,dist_eq_norm]; exact mem_ball_zero_iff.mp hy
  exact mem_ball.mpr (by linarith [dist_triangle y x o,mem_ball.mp hx])

theorem Represents.test_kernel (h : Represents o u w) (hx : x ∈ ball o (5/4))
    (hp : ContDiff ℝ ∞ p) (hs : Function.support p ⊆ ball (0:X) (1/8)) :
    conv p (mask o w) x = conv (Δ p) u x := by
  let φ (y : X) := p (x-y)
  have hφ : ContDiff ℝ 2 φ :=
    (hp.comp (contDiff_const.sub contDiff_id)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have ht : Function.support φ ⊆ ball o (3/2) := fun y hy =>
    ball_subset_ball (by norm_num) (kernel_inside hx (hs hy))
  have he := h _ hφ ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at he
  · calc
      _ = ∫ y, φ y * w y := by
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : p (x-y) = 0
        · simp [φ,hy]
        rw [mask_eq w (ball_subset_closedBall (kernel_inside hx (hs hy))),smul_eq_mul,mul_comm]
      _ = _ := he.symm.trans (integral_congr_ae (Eventually.of_forall fun y =>
        congrArg (u y * ·) (flip_lap hp x y)))
  intro y hy
  exact mul_eq_zero_of_left (by_contra fun he => hy (ht he)) _

/-- The probability profile before division by its (positive) mass. -/
def averageKernel (s : ℝ) (y : X) : ℝ :=
  shrink (rho n) s y / s^Module.finrank ℝ X

theorem average_smooth (s : ℝ) : ContDiff ℝ ∞ (averageKernel s : X → ℝ) :=
  ((rho_bump n).shrink_smooth s).div_const _

theorem average_compact (hs : 0 < s) : HasCompactSupport (averageKernel s : X → ℝ) :=
  ((rho_bump n).shrink_compact hs).mono' fun y hy =>
    subset_tsupport _ (show shrink (rho n) s y ≠ 0 from
      fun he => hy (by rw [averageKernel,he,zero_div]))

theorem average_support (hs : 0 < s) :
    Function.support (averageKernel s : X → ℝ) ⊆ ball (0:X) s := by
  intro y hy
  apply (rho_bump n).shrink_support hs
  exact subset_tsupport _ (show shrink (rho n) s y ≠ 0 from
    fun he => hy (by rw [averageKernel,he,zero_div]))

theorem average_conv (s : ℝ) (u : X → ℝ) (x : X) :
    conv (averageKernel s) u x = approx n s u x := by
  simp only [conv,averageKernel,approx,smul_eq_mul,← mul_div_assoc,integral_div]

theorem conv_sub (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hq : ContDiff ℝ ∞ q) (hd : HasCompactSupport q) (hu : LocallyIntegrable u volume)
    (x : X) : conv (p-q) u x = conv p u x - conv q u x := by
  have hi : Integrable (fun y => u y • p (x-y)) volume :=
    hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hp.continuous x
  have hj : Integrable (fun y => u y • q (x-y)) volume :=
    hd.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hq.continuous x
  simp only [conv,Pi.sub_apply,smul_sub,integral_sub hi hj]

end PDEWeak.RoughNewton
