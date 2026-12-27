import PDEWeak.RoughHessianWeak

/-!
# Testing mollified derivatives against a fixed bump

Transferred derivatives fall on a smooth compactly supported test.
Consequently local uniform convergence of the potentials determines the
limit of every fixed pairing, even for unbounded real second derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n

open scoped Distributions

private theorem adjoint (hc : ContDiff ℝ 2 u) (a b : X) (φ : 𝓓((⊤ : Opens X), ℝ)) :
    (∫ y, φ y * realHessian u y a b) = ∫ y, u y * realHessian φ y a b := by
  have h := congrArg (fun D => D φ)
    (lineDerivCLM_lineDerivCLM_regularDistribution (μ := volume) (Ω := ⊤) hc a b)
  simp only [Distribution.lineDerivCLM_apply,regularDistribution_apply,
    testFunction_lineDerivCLM_lineDerivCLM_apply,neg_neg] at h
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  have hs : realHessian φ y b a = realHessian φ y a b := by
    rw [realHessian_eq_fderiv,realHessian_eq_fderiv]
    exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp; norm_cast)).eq _ _
  dsimp only
  rw [hs,mul_comm]

theorem two (hu : Continuous u) (i : ℕ) : ContDiff ℝ 2 (approx u i) :=
  (smooth hu i).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)

theorem test_real (hu : Continuous u) (a b : X) (j : ℕ) (z : X) :
    Tendsto (fun i => ∫ y, kernel j z y * realHessian (approx u i) y a b)
      atTop (𝓝 (realHessian (approx u j) z a b)) := by
  let φ : 𝓓((⊤ : Opens X), ℝ) :=
    ⟨kernel j z, kernel_contDiff j z, kernel_compact j z, subset_univ _⟩
  have he (i : ℕ) : (∫ y, kernel j z y * realHessian (approx u i) y a b) =
      ∫ y, approx u i y * realHessian φ y a b := adjoint (two hu i) a b φ
  have hf : realHessian (approx u j) z a b = ∫ y, u y * realHessian φ y a b := by
    unfold approx mollify
    rw [realHessian_translationPairing hu.locallyIntegrable
      (bump n j).hasCompactSupport_normed (bump n j).contDiff_normed]
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg (u y * ·) (realHessian_comp_sub _ z y a b).symm
  simp_rw [he,hf]
  let g (y : X) := realHessian φ y a b
  have hg : Continuous g := continuous_realHessian
    (φ.contDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) a b
  have hs : HasCompactSupport g := φ.hasCompactSupport.of_isClosed_subset isClosed_closure
    (tsupport_realHessian_subset _ a b)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => (|u y|+1)*|g y|) ?_ ?_ ?_ ?_
  · filter_upwards with i using ((smooth hu i).continuous.mul hg).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_approx z 1 hu) 1 one_pos]
      with i hi
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hy : y ∈ tsupport (kernel j z)
    · have hsub := bump_support (by norm_num : (1:ℝ)/2+1/32 ≤ 1)
        (mem_ball_self (by norm_num : (0:ℝ) < 1/2) (x := z)) j hy
      have hh := hi y hsub
      rw [Real.dist_eq,abs_sub_comm] at hh
      have hb : |approx u i y| ≤ |u y| + 1 := by
        exact (abs_le.mpr ⟨by linarith [(abs_lt.mp hh).1,neg_le_abs (u y)],
          by linarith [(abs_lt.mp hh).2,le_abs_self (u y)]⟩)
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    change |approx u i y| * |g y| ≤ _
    rw [show g y = 0 from realHessian_eq_zero_of_notMem_tsupport hy a b,abs_zero,mul_zero,mul_zero]
  · exact ((hu.abs.add continuous_const).mul hg.abs).integrable_of_hasCompactSupport
      hs.abs.mul_left
  filter_upwards with y
  exact ((uniform_approx y 1 hu).tendsto_at (mem_ball_self one_pos)).mul_const _

def component (a b c d : X) (s : ℝ) (v : X → ℝ) (y : X) :=
  (realHessian v y a b + s * realHessian v y c d)/4

theorem continuous_component (hu : Continuous u) (a b c d : X) (s : ℝ) (i : ℕ) :
    Continuous (component a b c d s (approx u i)) :=
  ((continuous_realHessian (two hu i) a b).add
    (continuous_const.mul (continuous_realHessian (two hu i) c d))).div_const _

theorem test_component (hu : Continuous u) (a b c d : X) (s : ℝ) (j : ℕ) (z : X) :
    Tendsto (fun i => ∫ y, kernel j z y * component a b c d s (approx u i) y)
      atTop (𝓝 (component a b c d s (approx u j) z)) := by
  have h := ((test_real hu a b j z).add ((test_real hu c d j z).const_mul s)).div_const 4
  refine h.congr fun i => ?_
  have hi (v w : X) : Integrable (fun y => kernel j z y * realHessian (approx u i) y v w)
      volume := ((kernel_contDiff j z).continuous.mul
        (continuous_realHessian (two hu i) v w)).integrable_of_hasCompactSupport
          (kernel_compact j z).mul_right
  rw [← integral_const_mul,← integral_add (hi a b) ((hi c d).const_mul s),← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  unfold component
  ring

end PDEWeak.Rough
