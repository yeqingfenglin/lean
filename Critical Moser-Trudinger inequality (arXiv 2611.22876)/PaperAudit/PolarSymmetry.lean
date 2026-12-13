import PolarMirror
import PolarBase

/-! Radiality from the ordering of reflected pairs across offset lines. -/

set_option autoImplicit false
open Filter InnerProductSpace KEBall Set
open scoped RealInnerProductSpace Topology

namespace PaperAudit

private theorem compare_on_circle {w : E 1 → ℝ} (hc : Continuous w)
    (h : ∀ (e : E 1), ‖e‖ = 1 → ∀ t : ℝ, 0 < t → ∀ x,
      ‖x‖ < ‖Disc.mirror e t x‖ → w (Disc.mirror e t x) ≤ w x)
    (x y : E 1) (hxy : ‖x‖ = ‖y‖) : w y ≤ w x := by
  by_cases heq : y = x
  · exact (congrArg w heq).le
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  let e := ‖y - x‖⁻¹ • (y - x)
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
      inv_mul_cancel₀ hd.ne']
  have hi : 2 * ⟪e, x⟫ = -‖y - x‖ := by
    unfold e
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    field_simp
    nlinarith only [norm_sub_sq_real y x, congrArg (fun t : ℝ => t^2) hxy]
  have hy : Disc.mirror e 0 x = y := by
    rw [Disc.mirror, Disc.height, sub_zero, hi, neg_smul, sub_neg_eq_add]
    dsimp only [e]
    rw [smul_inv_smul₀ hd.ne', add_sub_cancel]
  have hcont : Continuous (fun t => w (Disc.mirror e t x)) := by
    unfold Disc.mirror Disc.height
    exact hc.comp (continuous_const.sub
      ((continuous_const.mul (continuous_const.sub continuous_id)).smul continuous_const))
  rw [← hy]
  apply le_of_tendsto (hcont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  apply h e he t ht x
  have hneg : Disc.height e t x < 0 := by unfold Disc.height; linarith
  have hp := mul_neg_of_pos_of_neg (by positivity : 0 < 4*t) hneg
  nlinarith only [Disc.mirror_norm he t x, hp, norm_nonneg x, norm_nonneg (Disc.mirror e t x)]

/-- For two points at the same distance from the origin, approximate
their perpendicular bisector by parallel lines with positive offset. -/
theorem radial_of_order {w : E 1 → ℝ} (hc : Continuous w)
    (h : ∀ (e : E 1), ‖e‖ = 1 → ∀ t : ℝ, 0 < t → ∀ x,
      ‖x‖ < ‖Disc.mirror e t x‖ → w (Disc.mirror e t x) ≤ w x) :
    ∀ x y : E 1, ‖x‖ = ‖y‖ → w x = w y := by
  intro x y hxy
  exact le_antisymm (compare_on_circle hc h y x hxy.symm) (compare_on_circle hc h x y hxy)

end PaperAudit

#print axioms PaperAudit.radial_of_order
