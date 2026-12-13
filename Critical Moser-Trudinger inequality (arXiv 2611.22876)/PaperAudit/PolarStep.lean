import PolarDerivative

/-! The regularized two-point rearrangement preserves the Lipschitz bound
and does not increase the Dirichlet energy. The estimate comes from pairing
points under the same measure-preserving reflection. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open KEBall MeasureTheory Metric Filter PaperAudit.Disc
open scoped ContDiff Topology

namespace PaperAudit
namespace Polar

variable {e x : E 1} {t L B ε : ℝ} {w : E 1 → ℝ}

theorem closer_iff (he : ‖e‖ = 1) (ht : 0 < t) (x : E 1) :
    ‖x‖ ≤ ‖mirror e t x‖ ↔ height e t x ≤ 0 := by
  have h := mirror_norm he t x
  constructor
  · intro hx
    have hs := pow_le_pow_left₀ (norm_nonneg x) hx 2
    by_contra! hh
    nlinarith [mul_pos ht hh]
  · intro hd
    by_contra! hh
    have hs := pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : 2 ≠ 0)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hd]

theorem step_properties (he : ‖e‖ = 1) (ht : 0 < t) (hw : GoodTest L B w)
    (hε : 0 < ε) (x : E 1) :
    0 ≤ step ε e t w x ∧ (1 ≤ ‖x‖ → step ε e t w x = 0) ∧
      |step ε e t w x - pol e t w x| ≤ ε := by
  unfold step pol
  have hp := hw.nonneg x
  have hq := hw.nonneg (mirror e t x)
  by_cases hh : height e t x ≤ 0
  · rw [if_pos hh, if_pos ((closer_iff he ht x).mpr hh)]
    obtain ⟨hn,hu,hl⟩ := cut_bounds hε (w (mirror e t x) - w x)
    refine ⟨add_nonneg hp hn, ?_, ?_⟩
    · intro hx
      have hy := hx.trans ((closer_iff he ht x).mpr hh)
      rw [hw.outside _ hx, hw.outside _ hy, sub_zero, cut_zero hε (by positivity), add_zero]
    · apply abs_le.mpr
      rcases le_total (w x) (w (mirror e t x)) with h | h
      · rw [max_eq_right h]
        rw [max_eq_left (sub_nonneg.mpr h)] at hu hl
        constructor <;> linarith
      · rw [max_eq_left h]
        rw [max_eq_right (sub_nonpos.mpr h)] at hu
        constructor <;> linarith
  · rw [if_neg hh, if_neg (mt (closer_iff he ht x).mp hh)]
    obtain ⟨hn,hu,hl⟩ := cut_bounds hε (w x - w (mirror e t x))
    refine ⟨sub_nonneg.mpr (hu.trans (max_le (sub_le_self _ hq) hp)), ?_, ?_⟩
    · intro hx
      rw [hw.outside _ hx, cut_zero hε (by linarith), sub_zero]
    · apply abs_le.mpr
      rcases le_total (w x) (w (mirror e t x)) with h | h
      · rw [min_eq_left h]
        rw [max_eq_right (sub_nonpos.mpr h)] at hu
        constructor <;> linarith
      · rw [min_eq_right h]
        rw [max_eq_left (sub_nonneg.mpr h)] at hu hl
        constructor <;> linarith

theorem step_bound (he : ‖e‖ = 1) (hw : GoodTest L B w)
    (hε : 0 < ε) (t : ℝ) (x : E 1) : ‖fderiv ℝ (step ε e t w) x‖ ≤ L := by
  obtain ⟨ha,hb⟩ := weight_bounds ε e t w x
  apply (deriv_bound he hw.smooth hε t x).trans
  have h₁ := mul_le_mul_of_nonneg_left (hw.bound x) (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left (hw.bound (mirror e t x)) ha
  linarith

private theorem mix_square {a b s v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hv : 0 ≤ v)
    (h : v ≤ (1 - s) * a + s * b) :
    v^2 ≤ (1 - s) * a^2 + s * b^2 := by
  apply (pow_le_pow_left₀ hv h 2).trans
  have hnn := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) (sq_nonneg (a - b))
  linarith

theorem paired_energy (he : ‖e‖ = 1) (hw : ContDiff ℝ 1 w)
    (hε : 0 < ε) (t : ℝ) (x : E 1) :
    ‖fderiv ℝ (step ε e t w) x‖^2 + ‖fderiv ℝ (step ε e t w) (mirror e t x)‖^2 ≤
      ‖fderiv ℝ w x‖^2 + ‖fderiv ℝ w (mirror e t x)‖^2 := by
  obtain ⟨ha,hb⟩ := weight_bounds ε e t w x
  have h₁ := deriv_bound he hw hε t x
  have h₂ := deriv_bound he hw hε t (mirror e t x)
  rw [weight_mirror he, mirror_involutive he t x] at h₂
  linarith [mix_square ha hb (norm_nonneg _) h₁, mix_square ha hb (norm_nonneg _) h₂]

theorem grad_integrable (hc : ContDiff ℝ 1 w) (hz : ∀ x, 1 ≤ ‖x‖ → w x = 0) :
    Integrable (fun x => ‖fderiv ℝ w x‖^2) := by
  apply ((contDiff_one_iff_fderiv.mp hc).2.norm.pow 2).integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0 : E 1) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hgt := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hn)
  have heq : w =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
    exact hz y (le_of_lt hy)
  apply hx
  simp [heq.fderiv_eq]

theorem integral_energy_le (he : ‖e‖ = 1) (ht : 0 < t) (hw : GoodTest L B w)
    (hε : 0 < ε) : (∫ x, ‖fderiv ℝ (step ε e t w) x‖^2) ≤ B := by
  let v := step ε e t w
  let F := fun x => ‖fderiv ℝ v x‖^2
  let G := fun x => ‖fderiv ℝ w x‖^2
  have hi : Integrable F := grad_integrable
    (contDiff_iff_contDiffAt.mpr fun x => (step_deriv hw.smooth hε e t x).1)
    (fun x => (step_properties he ht hw hε x).2.1)
  have hj : Integrable G := grad_integrable hw.smooth hw.outside
  have hm := mirror_measurePreserving he t
  have hemb := (mirror_isometry he t).isClosedEmbedding.measurableEmbedding
  have hri : Integrable (fun x => F (mirror e t x)) := hm.integrable_comp_of_integrable hi
  have hrj : Integrable (fun x => G (mirror e t x)) := hm.integrable_comp_of_integrable hj
  have ha : (∫ x, F x + F (mirror e t x)) ≤ ∫ x, G x + G (mirror e t x) :=
    integral_mono (hi.add hri) (hj.add hrj) (fun x => paired_energy he hw.smooth hε t x)
  rw [integral_add hi hri, integral_add hj hrj, hm.integral_comp hemb F,
    hm.integral_comp hemb G] at ha
  apply le_trans _ hw.energy
  change (∫ x, F x) ≤ ∫ x, G x
  linarith

end Polar

/-- One smooth approximation to polarization preserves the constraints of
the original test, including the same energy and gradient bounds. -/
theorem polar_step {e : E 1} {t L B ε : ℝ} {w : E 1 → ℝ}
    (he : ‖e‖ = 1) (ht : 0 < t) (hw : GoodTest L B w) (hε : 0 < ε) :
    ∃ v, GoodTest L B v ∧ ∀ x, |v x - pol e t w x| ≤ ε := by
  have h := Polar.step_properties he ht hw hε
  refine ⟨Polar.step ε e t w, ?_, fun x => (h x).2.2⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (Polar.step_deriv hw.smooth hε e t x).1,
    fun x => (h x).1, fun x => (h x).2.1, Polar.step_bound he hw hε t,
    Polar.integral_energy_le he ht hw hε⟩

end PaperAudit

#print axioms PaperAudit.polar_step
