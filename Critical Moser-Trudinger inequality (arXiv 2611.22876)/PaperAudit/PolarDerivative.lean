import PolarCut
import PolarMirror
import PolarBase

/-! A continuously differentiable polarization. Near the reflecting line
the transfer vanishes. At reflected points the same coefficient mixes the
two differentials, with the covectors pulled back by the reflection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open KEBall Filter PaperAudit.Disc
open scoped ContDiff Topology

noncomputable section
namespace PaperAudit.Polar

variable {e x : E 1} {t ε : ℝ} {w : E 1 → ℝ}

def step (ε : ℝ) (e : E 1) (t : ℝ) (w : E 1 → ℝ) (x : E 1) : ℝ :=
  if height e t x ≤ 0 then w x + cut ε (w (mirror e t x) - w x)
  else w x - cut ε (w x - w (mirror e t x))

def weight (ε : ℝ) (e : E 1) (t : ℝ) (w : E 1 → ℝ) (x : E 1) : ℝ :=
  if height e t x ≤ 0 then slope ε (w (mirror e t x) - w x)
  else slope ε (w x - w (mirror e t x))

theorem weight_bounds (ε : ℝ) (e : E 1) (t : ℝ) (w : E 1 → ℝ) (x : E 1) :
    0 ≤ weight ε e t w x ∧ weight ε e t w x ≤ 1 := by
  unfold weight
  split <;> exact slope_bounds _ _

theorem weight_mirror (he : ‖e‖ = 1) (ε t : ℝ) (w : E 1 → ℝ) (x : E 1) :
    weight ε e t w (mirror e t x) = weight ε e t w x := by
  unfold weight
  rw [height_mirror he, mirror_involutive he t x]
  rcases lt_trichotomy (height e t x) 0 with h | h | h
  · rw [if_neg (by linarith : ¬ -height e t x ≤ 0), if_pos h.le]
  · have hr : mirror e t x = x := by simp [mirror, h]
    simp [hr, h]
  · rw [if_pos (by linarith : -height e t x ≤ 0), if_neg h.not_ge]

theorem step_deriv (hw : ContDiff ℝ 1 w) (hε : 0 < ε) (e : E 1) (t : ℝ) (x : E 1) :
    ContDiffAt ℝ 1 (step ε e t w) x ∧
    fderiv ℝ (step ε e t w) x =
      (1 - weight ε e t w x) • fderiv ℝ w x +
      weight ε e t w x • fderiv ℝ (w ∘ mirror e t) x := by
  let g := w ∘ mirror e t
  have hg : ContDiff ℝ 1 g := hw.comp ((mirror_smooth e t).of_le (by simp))
  have dw := (hw.differentiable (by simp) x).hasFDerivAt
  have dg := (hg.differentiable (by simp) x).hasFDerivAt
  have hheight := (height_smooth e t).continuous
  rcases lt_trichotomy (height e t x) 0 with h | h | h
  · have heq : step ε e t w =ᶠ[𝓝 x] fun y => w y + cut ε (g y - w y) := by
      filter_upwards [(isOpen_lt hheight continuous_const).mem_nhds h] with y hy
      exact if_pos (le_of_lt hy)
    refine ⟨(hw.add ((cut_smooth ε).comp (hg.sub hw))).contDiffAt.congr_of_eventuallyEq heq, ?_⟩
    have hd := dw.add ((cut_deriv ε _).comp_hasFDerivAt x (dg.sub dw))
    rw [heq.fderiv_eq]
    change fderiv ℝ (w + cut ε ∘ (g - w)) x = _
    rw [hd.fderiv, weight, if_pos h.le]
    simp only [g, Pi.sub_apply, Function.comp_apply]
    module
  · have hm : mirror e t x = x := by simp [mirror, h]
    have hf : g x = w x := by simp [g, hm]
    have had : ∀ᶠ y in 𝓝 x, |g y - w y| < ε / 2 :=
      (isOpen_lt (hg.continuous.sub hw.continuous).abs continuous_const).mem_nhds
        (by simp [hf, hε])
    have heq : step ε e t w =ᶠ[𝓝 x] w := by
      filter_upwards [had] with y hy
      have h₁ := (le_abs_self (g y - w y)).trans hy.le
      have h₂ := (neg_le_abs (g y - w y)).trans hy.le
      rw [neg_sub] at h₂
      unfold step
      change (if _ then w y + cut ε (g y - w y) else w y - cut ε (w y - g y)) = w y
      rw [cut_zero hε h₁, cut_zero hε h₂, add_zero, sub_zero, ite_self]
    refine ⟨hw.contDiffAt.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq]
    have ha : weight ε e t w x = 0 := by
      rw [weight, if_pos h.le, hm, sub_self]
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [ha, zero_smul, sub_zero, one_smul, add_zero]
  · have heq : step ε e t w =ᶠ[𝓝 x] fun y => w y - cut ε (w y - g y) := by
      filter_upwards [(isOpen_lt continuous_const hheight).mem_nhds h] with y hy
      exact if_neg (not_le.mpr hy)
    refine ⟨(hw.sub ((cut_smooth ε).comp (hw.sub hg))).contDiffAt.congr_of_eventuallyEq heq, ?_⟩
    have hd := dw.sub ((cut_deriv ε _).comp_hasFDerivAt x (dw.sub dg))
    rw [heq.fderiv_eq]
    change fderiv ℝ (w - cut ε ∘ (w - g)) x = _
    rw [hd.fderiv, weight, if_neg h.not_ge]
    simp only [g, Pi.sub_apply, Function.comp_apply]
    module

theorem deriv_bound (he : ‖e‖ = 1) (hw : ContDiff ℝ 1 w) (hε : 0 < ε) (t : ℝ) (x : E 1) :
    ‖fderiv ℝ (step ε e t w) x‖ ≤
      (1 - weight ε e t w x) * ‖fderiv ℝ w x‖ +
      weight ε e t w x * ‖fderiv ℝ w (mirror e t x)‖ := by
  obtain ⟨ha,hb⟩ := weight_bounds ε e t w x
  rw [(step_deriv hw hε e t x).2]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hb), Real.norm_of_nonneg ha,
    norm_fderiv_mirror he t (hw.differentiable (by simp))]

end PaperAudit.Polar
