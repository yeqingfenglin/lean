import PDEWeak.RoughPoissonSpace
import PDEWeak.RoughCofactor

/-!
# Sobolev regularity of the normalized Green difference

Twice integrating by parts on compactly supported tests identifies
the classical Hessian of the Green average with its weak Hessian.
The original potential contributes its weak Hessian, with no further
regularity assumption on its second derivatives.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
open MeasureTheory Metric Set Filter InteriorCMA
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson

variable {n : ℕ} {o a b : ComplexModel n} {u v F G ψ : ComplexModel n → ℝ}
  {r t : ℝ} {p : ℝ≥0∞}
local notation "X" => ComplexModel n

private theorem localized_test (ht : tsupport ψ ⊆ ball o r) (F : X → ℝ) :
    (∫ y, F y * ψ y) = ∫ y in ball o r, ψ y * F y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx),zero_mul])]
  exact integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))

theorem classical_entry (hv : ∀ x ∈ closedBall o r, ContDiffAt ℝ 2 v x)
    (a b : X) : Entry o r v a b (fun x => fderiv ℝ (fderiv ℝ v) x a b) := by
  have hv₁ : LocallyLipschitzOn (ball o r) v := by
    intro x hx
    have hd : ContDiffAt ℝ 1 v x := (hv x (ball_subset_closedBall hx)).of_le (by norm_num)
    obtain ⟨C,U,hU,hl⟩ := hd.exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩
  have hv₂ : LocallyLipschitzOn (ball o r) (fderiv ℝ v) := by
    intro x hx
    have hd : ContDiffAt ℝ 1 (fderiv ℝ v) x :=
      (hv x (ball_subset_closedBall hx)).fderiv_right (by norm_num)
    obtain ⟨C,U,hU,hl⟩ := hd.exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩
  intro φ hφ ht
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall o r) ((subset_tsupport _).trans (ht.trans ball_subset_closedBall))
  have h₁ : (∫ x in ball o r, φ x * fderiv ℝ (fderiv ℝ v) x a b) =
      -(∫ x in ball o r, Energy.d a φ x * fderiv ℝ v x b) :=
    RoughSobolev.integral_fderiv isOpen_ball hv₂ (ContinuousLinearMap.apply ℝ ℝ b) a hφ hc ht
  have h₂ : (∫ x in ball o r, Energy.d a φ x * fderiv ℝ v x b) =
      -(∫ x in ball o r, Energy.d b (Energy.d a φ) x * v x) :=
    RoughSobolev.integral_fderiv isOpen_ball hv₁ (ContinuousLinearMap.id ℝ ℝ) b
      (Energy.smooth hφ a) (Energy.compact hc a) ((tsupport_fderiv_apply_subset ℝ a).trans ht)
  rw [localized_test ht,localized_test ((support_second φ a b).trans ht),h₁,h₂,neg_neg,
    Energy.swap hφ b a,Energy.d2 hφ]

theorem W2p.of_classical (hv : ∀ x ∈ closedBall o r, ContDiffAt ℝ 2 v x)
    (p : ℝ≥0∞) : W2p o r v p := by
  apply HessianLp.sobolev _ (fun x hx => (hv x hx).of_le (by norm_num))
  intro a b
  refine ⟨_,?_,classical_entry hv a b⟩
  apply memLp_on_ball
  intro x hx
  have hd : ContDiffAt ℝ 1 (fderiv ℝ v) x := (hv x hx).fderiv_right (by norm_num)
  exact (((hd.continuousAt_fderiv one_ne_zero).clm_apply
    continuousAt_const).clm_apply continuousAt_const).continuousWithinAt

theorem test_integrable (hF : MemLp F p (volume.restrict (ball o r)))
    (hp : 1 ≤ p) (hψ : ContDiff ℝ ∞ ψ) (ht : tsupport ψ ⊆ ball o r) :
    Integrable (fun y => F y * ψ y) volume := by
  have : IsFiniteMeasure (volume.restrict (ball o r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable ((ball o r).indicator F) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hF.integrable hp)
  have hc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall o r) ((subset_tsupport _).trans (ht.trans ball_subset_closedBall))
  apply (hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hψ.continuous hc).congr
  filter_upwards with y
  rw [smul_eq_mul]
  by_cases hy : y ∈ ball o r
  · rw [indicator_of_mem hy]
  rw [image_eq_zero_of_notMem_tsupport (mt (@ht y) hy),mul_zero,mul_zero]

theorem Entry.sub_div (hv : Entry o r v a b G) (hu : Entry o r u a b F)
    (hv₀ : MemLp v p (volume.restrict (ball o r))) (hu₀ : MemLp u p (volume.restrict (ball o r)))
    (hg : MemLp G p (volume.restrict (ball o r))) (hf : MemLp F p (volume.restrict (ball o r)))
    (hp : 1 ≤ p) (c : ℝ) :
    Entry o r (fun x => (v x-u x)/c) a b (fun x => (G x-F x)/c) := by
  intro φ hφ ht
  have h₂ := smooth_second hφ a b
  have ht₂ := (support_second φ a b).trans ht
  simp only [div_mul_eq_mul_div,sub_mul]
  rw [integral_div,integral_div,
    integral_sub (test_integrable hg hp hφ ht) (test_integrable hf hp hφ ht),
    integral_sub (test_integrable hv₀ hp h₂ ht₂) (test_integrable hu₀ hp h₂ ht₂),
    hv φ hφ ht,hu φ hφ ht]

/-- The Green quotient used before the cofactor inequality in Section 4.
The exponent may also be infinite if the initial Sobolev hypothesis holds. -/
theorem W2p.normalized_radius (hw : W2p o r u p) (hr : r ≤ 13/8)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hp : 1 ≤ p)
    (ht : 0 < t) (ht' : t ≤ 1/8) :
    W2p o r (Annuli.normalized u t) p := by
  have hv (x : X) (hx : x ∈ closedBall o r) : ContDiffAt ℝ 2 (green u t) x :=
    Rough.green_two_large hd ht ht' (closedBall_subset_closedBall hr hx)
  have hW := W2p.of_classical hv p
  have hreg (x : X) (hx : x ∈ closedBall o r) :
      ContDiffAt ℝ 1 (Annuli.normalized u t) x := by
    have hx' : x ∈ ball o 2 := closedBall_subset_ball (by linarith : r < 2) hx
    exact (((hv x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).sub
      (hd.contDiffAt (isOpen_ball.mem_nhds hx'))).div_const _
  apply HessianLp.sobolev _ hreg
  intro a b
  obtain ⟨F,hF,hf⟩ := hw.second a b
  obtain ⟨G,hG,hg⟩ := hW.second a b
  refine ⟨_,?_,hg.sub_div hf hW.zero hw.zero hG hF hp (t^2)⟩
  simpa only [Pi.sub_apply,div_eq_mul_inv] using (hG.sub hF).mul_const (t^2)⁻¹

theorem W2p.normalized (hw : W2p o (3/2) u p)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hp : 1 ≤ p) (ht : 0 < t) (ht' : t ≤ 1/8) :
    W2p o (3/2) (Annuli.normalized u t) p :=
  hw.normalized_radius (by norm_num) hd hp ht ht'

end PDEWeak.RoughPoisson
