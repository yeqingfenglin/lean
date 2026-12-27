import InteriorCMA.Endpoint

/-!
# The inner ball and the annulus of the truncated Newton kernel

The volume of the inner ball cancels the scale factor in the smooth
Hessian bound. On the entire remaining annulus use the actual Newton
Hessian cutoff estimate from the weak Harnack inequality.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set MeasureTheory InteriorCMA.Annuli
open scoped ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {M H A : ℝ}
local notation "X" => ComplexModel n

theorem inner_bound (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/8 → ∀ (p v : X → ℝ) (x a b : X),
      ContDiff ℝ ∞ p → Continuous v →
      (∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) → WeakHarnack v x H →
      ‖a‖ = 1 → ‖b‖ = 1 →
      (∀ y ∈ ball (0:X) s, ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ A/s^Module.finrank ℝ X) →
      (∀ y : X, s ≤ ‖y‖ → fderiv ℝ (fderiv ℝ p) y a b =
        2 * fderiv ℝ (fderiv ℝ potential) y a b) →
      |∫ y in ball (0:X) (1/8), fderiv ℝ (fderiv ℝ p) y a b * v (x-y)| ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  have hd : 2 < Module.finrank ℝ X := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
    simp [ComplexModel]
    omega
  let B := (Module.finrank ℝ X : ℝ) + 1
  let D := factor X B H * (2*M+1/48) + factor X B M
  refine ⟨A * M * volume.real (ball (0:X) 1) + 2 * D,by unfold D factor B; positivity,?_⟩
  intro s hs hs' p v x a b hp hv hbound hh ha hb hinner houter
  let f (y : X) := fderiv ℝ (fderiv ℝ p) y a b * v (x-y)
  have hc : Continuous f := by
    have h₂ := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hp).2).2
    exact ((h₂.continuous.clm_apply continuous_const).clm_apply continuous_const).mul
      (hv.comp (continuous_const.sub continuous_id))
  have hi : IntegrableOn f (ball (0:X) (1/8)) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hsmall : |∫ y in ball (0:X) s, f y| ≤ A * M * volume.real (ball (0:X) 1) := by
    rw [← Real.norm_eq_abs]
    apply (norm_setIntegral_le_of_norm_le_const (C := A/s^Module.finrank ℝ X * M)
      measure_ball_lt_top ?_).trans
    · rw [volume_scaling _ hs]
      exact le_of_eq (by field_simp)
    intro y hy
    have hxy : x-y ∈ ball x s := by
      simpa [mem_ball,dist_eq_norm,sub_eq_add_neg] using hy
    obtain ⟨hlo,hup⟩ := hbound _ (ball_subset_ball (by linarith : s ≤ 1/4) hxy)
    have h₁ := (fderiv ℝ (fderiv ℝ p) y).le_of_opNorm_le (hinner y hy) a
    rw [ha,mul_one] at h₁
    have h₂ := (fderiv ℝ (fderiv ℝ p) y a).le_of_opNorm_le h₁ b
    rw [hb,mul_one] at h₂
    unfold f
    rw [norm_mul,Real.norm_of_nonneg hlo]
    exact mul_le_mul h₂ hup hlo (by positivity)
  have hband : |∫ y in band s (1/8), f y| ≤ 2 * D := by
    have hbnd := hessian_cutoffs hd a b hv.measurable hbound hH hh hs hs'
    simp only [ha,hb,mul_one] at hbnd
    have he : (∫ y in band s (1/8), f y) = 2 *
        ∫ y in band s (1/8), fderiv ℝ (fderiv ℝ potential) y a b * v (x-y) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (measurable_band _ _)
      intro y hy
      have hlow : s ≤ ‖y‖ := by simpa [mem_ball] using hy.2
      unfold f
      rw [houter y hlow,mul_assoc]
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hbnd (by norm_num)
  have hsub : ball (0:X) s ⊆ ball 0 (1/8) := ball_subset_ball hs'
  change |∫ y in ball (0:X) (1/8), f y| ≤ _
  rw [← union_sdiff_cancel hsub,setIntegral_union disjoint_sdiff_right (measurable_band _ _)
    (hi.mono_set hsub) (hi.mono_set sdiff_subset)]
  exact (abs_add_le _ _).trans (add_le_add hsmall hband)

end PDEWeak.RoughNewton
