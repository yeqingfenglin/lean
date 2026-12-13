import DiscPlane
import KEBall.SphereMeasure

/-! Test functions for successive two-point rearrangements on the disc. -/
set_option autoImplicit false
open KEBall MeasureTheory
noncomputable section
namespace PaperAudit

def pol (e : E 1) (t : ℝ) (w : E 1 → ℝ) (x : E 1) : ℝ :=
  if ‖x‖ ≤ ‖Disc.mirror e t x‖ then max (w x) (w (Disc.mirror e t x))
  else min (w x) (w (Disc.mirror e t x))

structure GoodTest (L B : ℝ) (w : E 1 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 w
  nonneg : ∀ x, 0 ≤ w x
  outside : ∀ x, 1 ≤ ‖x‖ → w x = 0
  bound : ∀ x, ‖fderiv ℝ w x‖ ≤ L
  energy : (∫ x, ‖fderiv ℝ w x‖^2) ≤ B

end PaperAudit
