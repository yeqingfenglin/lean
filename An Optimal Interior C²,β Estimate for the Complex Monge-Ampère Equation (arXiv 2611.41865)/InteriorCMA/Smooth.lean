import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Convolutions, their Hessians, and affine changes of variables
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Set MeasureTheory Filter Laplacian
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace InteriorCMA.Poisson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convolve a continuous scalar field with a compactly supported kernel. -/
def conv (g : E → F) (u : E → ℝ) (x : E) : F := ∫ y, u y • g (x-y)

variable {g : E → F} {u : E → ℝ}

theorem conv_deriv (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hu : Continuous u) (x : E) :
    HasFDerivAt (conv g u) (conv (fderiv ℝ g) u x) x := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hu.locallyIntegrable (μ := volume)) (hg.of_le (by simp)) x
  exact h

theorem conv_second (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hu : Continuous u) (x : E) :
    HasFDerivAt (fderiv ℝ (conv g u)) (conv (fderiv ℝ (fderiv ℝ g)) u x) x := by
  rw [show fderiv ℝ (conv g u) = conv (fderiv ℝ g) u from
    funext fun y => (conv_deriv hc hg hu y).fderiv]
  exact conv_deriv (hc.fderiv ℝ) (contDiff_infty_iff_fderiv.mp hg).2 hu x

variable {p : E → ℝ}

theorem conv_hessian (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hu : Continuous u) (x : E) (M : ℝ) :
    fderiv ℝ (fderiv ℝ (conv p u)) x =
      conv (fderiv ℝ (fderiv ℝ p)) (fun y => u y - M) x := by
  let _ : Measure.IsNegInvariant (volume : Measure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  have he : conv p (fun y => u y - M) = fun z => conv p u z - M * ∫ y, p y := by
    ext z
    have hi (w : E → ℝ) (hw : Continuous w) :
        Integrable (fun y => w y • p (z-y)) volume :=
      hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hw.locallyIntegrable hp.continuous z
    unfold conv
    simp_rw [sub_smul]
    rw [integral_sub (hi _ hu) (hi _ continuous_const)]
    simp only [smul_eq_mul, integral_const_mul]
    rw [integral_sub_left_eq_self p volume z]
  rw [← (conv_second hc hp (u := fun y => u y - M) (hu.sub continuous_const) x).fderiv,he]
  have he' : fderiv ℝ (fun z => conv p u z - M * ∫ y, p y) = fderiv ℝ (conv p u) :=
    funext fun z => ((conv_deriv hc hp hu z).sub_const _).fderiv.trans
      (conv_deriv hc hp hu z).fderiv.symm
  rw [he']

theorem conv_bound (hu : Continuous u) {s A : ℝ}
    (hs : Function.support g ⊆ ball (0:E) s) (hA : ∀ z, ‖g z‖ ≤ A)
    (x : E) :
    ‖conv g u x‖ ≤ A * ∫ y in ball x s, |u y| := by
  have he : (∫ y, u y • g (x-y)) = ∫ y in ball x s, u y • g (x-y) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : g (x-y) = 0 := by
      by_contra h
      exact hy (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hs h)
    simp [hz]
  unfold conv
  rw [he,← integral_const_mul]
  apply norm_integral_le_of_norm_le
  · exact ((continuous_const.mul hu.abs).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  filter_upwards with y
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem affine_hessian (hp : ContDiff ℝ ∞ p) (c : ℝ) (z y a b : E) :
    fderiv ℝ (fderiv ℝ (fun w => p (c • w + z))) y a b =
      c^2 * fderiv ℝ (fderiv ℝ p) (c • y + z) a b := by
  let T (w : E) := c • w + z
  have hT (w : E) : HasFDerivAt T (c • ContinuousLinearMap.id ℝ E) w :=
    ((hasFDerivAt_id w).const_smul c).add_const z
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_fderiv.mp hp
  have he : fderiv ℝ (fun w => p (c • w + z)) = c • ((fderiv ℝ p) ∘ T) := by
    ext w v
    change fderiv ℝ (p ∘ T) w v = _
    rw [((hd (T w)).hasFDerivAt.comp w (hT w)).fderiv]
    simp
  have hf := (((contDiff_infty_iff_fderiv.mp hc).1 (T y)).hasFDerivAt.comp y
    (hT y)).const_smul c
  rw [he, hf.fderiv]
  simp [T, sq, mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
theorem affine_laplacian (hp : ContDiff ℝ ∞ p) (c : ℝ) (z y : E) :
    (Δ fun w => p (c • w + z)) y = c^2 * (Δ p) (c • y + z) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, affine_hessian hp, Finset.mul_sum]

end InteriorCMA.Poisson
