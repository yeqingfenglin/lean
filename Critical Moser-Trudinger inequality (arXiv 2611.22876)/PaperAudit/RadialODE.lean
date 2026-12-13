import KEBall.RayODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Two first integrals for the radial Liouville equation

The independent variable is the squared distance from the centre. The flux
is continuous at the origin, although its expression using the derivative
of the profile is needed only in the open interval.
-/

set_option autoImplicit false
open Set

namespace PaperAudit

private theorem eq_at_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 t) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    f t = f 0 := by
  rcases ht.1.eq_or_lt with he | h
  · exact congrArg f he.symm
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
    (hc.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr h.ne'))

theorem radial_flux_identity {v q : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hv : ContinuousOn v (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hv1 : v 1 = 0) (hq0 : q 0 = 0)
    (hODE : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt v (deriv v t) t ∧ q t = t * deriv v t ∧
      HasDerivAt q (μ * Real.exp (-v t)) t) :
    0 < q 1 ∧ q 1 < 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t = 2 - (2 - q 1) * Real.exp (-v t / 2) := by
  have first (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      q t ^ 2 - 2 * q t + 2 * μ * t * Real.exp (-v t) = 0 := by
    let G := fun s : ℝ => q s ^ 2 - 2 * q s + 2 * μ * s * Real.exp (-v s)
    have hc : ContinuousOn G (Icc 0 1) :=
      ((hq.pow 2).sub (continuousOn_const.mul hq)).add
        ((continuousOn_const.mul continuousOn_id).mul (Real.continuous_exp.comp_continuousOn hv.neg))
    have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G 0 s := by
      intro s hs
      obtain ⟨dv, h, dq⟩ := hODE s hs
      have dG := ((dq.pow 2).sub (dq.const_mul 2)).add
        (((hasDerivAt_id' s).const_mul (2 * μ)).mul dv.neg.exp)
      refine dG.congr_deriv ?_
      rw [h, Pi.neg_apply]
      ring
    have h := eq_at_zero hc hd t ht
    simpa [G,hq0] using h
  have hp : 0 < q 1 ∧ q 1 < 2 := by
    have h := first 1 ⟨zero_le_one, le_rfl⟩
    rw [hv1, neg_zero, Real.exp_zero] at h
    constructor
    · nlinarith [sq_nonneg (q 1)]
    · by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (zero_le_two.trans hh)]
  refine ⟨hp.1, hp.2, ?_⟩
  let F := fun s : ℝ => (2 - q s) * Real.exp (v s / 2)
  have hc : ContinuousOn F (Icc 0 1) :=
    (continuousOn_const.sub hq).mul (Real.continuous_exp.comp_continuousOn (hv.div_const 2))
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 s := by
    intro s hs
    obtain ⟨dv, h, dq⟩ := hODE s hs
    have dF := (dq.const_sub 2).mul (dv.div_const 2).exp
    have hf := first s ⟨hs.1.le,hs.2.le⟩
    refine dF.congr_deriv ?_
    apply mul_left_cancel₀ hs.1.ne'
    rw [h] at hf ⊢
    linear_combination -Real.exp (v s / 2) / 2 * hf
  intro t ht
  have h := (eq_at_zero hc hd t ht).trans (eq_at_zero hc hd 1 ⟨zero_le_one, le_rfl⟩).symm
  dsimp only [F] at h
  rw [hv1, zero_div, Real.exp_zero, mul_one] at h
  have he : Real.exp (v t / 2) * Real.exp (-v t / 2) = 1 := by
    rw [← Real.exp_add, show v t / 2 + -v t / 2 = 0 by ring, Real.exp_zero]
  rw [← h, mul_assoc, he, mul_one]
  ring

end PaperAudit
