import DiscPlane
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Geometry and measure preservation for affine reflection in a line. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KEBall MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace PaperAudit.Disc

variable {e : E 1}

theorem height_mirror (he : ‖e‖ = 1) (t : ℝ) (x : E 1) :
    height e t (mirror e t x) = -height e t x := by
  unfold mirror height
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem mirror_involutive (he : ‖e‖ = 1) (t : ℝ) : Function.Involutive (mirror e t) := by
  intro x
  change mirror e t x - (2 * height e t (mirror e t x)) • e = x
  rw [height_mirror he, mirror]
  module

theorem mirror_measurePreserving (he : ‖e‖ = 1) (t : ℝ) :
    MeasurePreserving (mirror e t) volume volume := by
  rw [show mirror e t = (fun z => (2 * t) • e + z) ∘
      (Submodule.span ℝ {e})ᗮ.reflection from funext (mirror_affine he t)]
  exact (measurePreserving_add_left volume ((2 * t) • e)).comp
    (Submodule.span ℝ {e})ᗮ.reflection.measurePreserving

theorem mirror_isometry (he : ‖e‖ = 1) (t : ℝ) : Isometry (mirror e t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [mirror_affine he, mirror_affine he, dist_add_left]
  exact (Submodule.span ℝ {e})ᗮ.reflection.isometry.dist_eq x y

theorem norm_fderiv_mirror (he : ‖e‖ = 1) (t : ℝ) {w : E 1 → ℝ}
    (hw : Differentiable ℝ w) (x : E 1) :
    ‖fderiv ℝ (w ∘ mirror e t) x‖ = ‖fderiv ℝ w (mirror e t x)‖ := by
  let R := (Submodule.span ℝ {e})ᗮ.reflection
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : HasFDerivAt (mirror e t) T x := by
    rw [show mirror e t = fun z => (2 * t) • e + T z from funext (mirror_affine he t)]
    exact T.hasFDerivAt.const_add _
  rw [((hw _).hasFDerivAt.comp x hD).fderiv]
  let f := fderiv ℝ w (mirror e t x)
  change ‖f.comp T‖ = ‖f‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖f (R z)‖ ≤ ‖f‖ * ‖z‖
    simpa only [R.norm_map] using f.le_opNorm (R z)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have h := (f.comp T).le_opNorm (R.symm z)
    change ‖f (R (R.symm z))‖ ≤ _ at h
    simpa only [R.apply_symm_apply, R.symm.norm_map] using h

end PaperAudit.Disc
