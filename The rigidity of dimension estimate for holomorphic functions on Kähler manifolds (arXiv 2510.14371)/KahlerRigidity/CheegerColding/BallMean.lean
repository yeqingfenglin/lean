import KahlerRigidity.CheegerColding.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Euclidean ball means yield a common smooth averaging kernel

Integrating the identities over the radii with a smooth radial weight
produces a compactly supported convolution kernel. The kernel depends
only on the dimension. In particular a function and its square can be
tested with exactly the same kernel.
-/

noncomputable section

namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Set Filter MvPolynomial
open scoped ContDiff Pointwise

variable {k : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin k)

/-- The centered ball mean-value equation in translation coordinates. -/
def BallMeanValue (F : Y → ℂ) : Prop :=
  Continuous F ∧ ∀ x, ∀ r : ℝ, 0 < r → (∫ t in ball (0 : Y) r, (F (x - t) - F x)) = 0

/-- Integrate a family of zero ball means in the radius. -/
theorem integral_radial_smul_zero {g : Y → ℂ} (hg : Continuous g)
    (hb : ∀ r : ℝ, 0 < r → (∫ y in ball (0 : Y) r, g y) = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ₀ : ∀ r : ℝ, 1 ≤ r → φ r = 0) :
    (∫ y : Y, φ ‖y‖ • g y) = 0 := by
  let S : Set (ℝ × Y) := {p | ‖p.2‖ < p.1 ∧ p.1 ≤ 1}
  let D := fun p : ℝ × Y => (-deriv φ p.1) • g p.2
  have hs : MeasurableSet S :=
    (measurableSet_lt continuous_snd.norm.measurable continuous_fst.measurable).inter
      (measurableSet_le continuous_fst.measurable measurable_const)
  have hd : Continuous D :=
    ((hφ.continuous_deriv le_rfl).comp continuous_fst).neg.smul (hg.comp continuous_snd)
  have hi : Integrable (S.indicator D) ((volume : Measure ℝ).prod (volume : Measure Y)) := by
    apply IntegrableOn.integrable_indicator _ hs
    refine (hd.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : Y) 1))).mono_set ?_
    rintro ⟨t,y⟩ ⟨hy,ht⟩
    exact ⟨⟨(norm_nonneg y).trans hy.le,ht⟩,
      by simpa [mem_closedBall] using hy.le.trans ht⟩
  have hleft (t : ℝ) : (∫ y : Y, S.indicator D (t,y)) = 0 := by
    by_cases ht : t ≤ 1
    · have he : (fun y : Y => S.indicator D (t,y)) =
          (ball (0 : Y) t).indicator (fun y => (-deriv φ t) • g y) := by
        funext y
        simp [S, D, Set.indicator, mem_ball, ht]
      rw [he,integral_indicator measurableSet_ball,integral_smul]
      rcases le_or_gt t 0 with h | h
      · simp [ball_eq_empty.mpr h]
      · rw [hb _ h, smul_zero]
    · simp [S, Set.indicator, ht]
  have hright (y : Y) : (∫ t : ℝ, S.indicator D (t,y)) = φ ‖y‖ • g y := by
    have he : (fun t : ℝ => S.indicator D (t,y)) =
        (Ioc ‖y‖ 1).indicator (fun t => (-deriv φ t) • g y) := by
      funext t
      simp [S, D, Set.indicator]
    rw [he, integral_indicator measurableSet_Ioc, integral_smul_const, integral_neg]
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · rw [← intervalIntegral.integral_of_le hy,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ.contDiffOn hy,
        hφ₀ 1 le_rfl, zero_sub, neg_neg]
    · simp [Ioc_eq_empty_of_le hy.le,hφ₀ _ hy.le]
  have hf := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  simpa only [hleft,hright,integral_zero] using hf

/-- A single positive, smooth radial kernel works for all functions satisfying ball means. -/
theorem exists_ball_kernel (k : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall 0 1 ∧ (∀ x, 0 ≤ χ x) ∧ 0 < χ 0 ∧
      (∀ x y, ‖x‖ = ‖y‖ → χ x = χ y) ∧ (∫ t, χ t) = 1 ∧
      ∀ F : EuclideanSpace ℝ (Fin k) → ℂ, BallMeanValue F → ∀ x, ∀ r : ℝ,
        0 < r → F x = ∫ t, χ t • F (x - r • t) := by
  let φ := fun t : ℝ => expNegInvGlue (1 - t^2)
  let w := fun y : EuclideanSpace ℝ (Fin k) => φ ‖y‖
  have hφ : ContDiff ℝ ∞ φ :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hw : ContDiff ℝ ∞ w :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hφ₀ (r : ℝ) (hr : 1 ≤ r) : φ r = 0 :=
    expNegInvGlue.zero_of_nonpos (by nlinarith)
  have hw₀ (y) (hy : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) : w y = 0 :=
    hφ₀ _ (by simp [mem_closedBall] at hy; exact hy.le)
  have hs : tsupport w ⊆ closedBall 0 1 :=
    closure_minimal (fun y hy => by_contra fun h => hy (hw₀ y h)) isClosed_closedBall
  have hc : HasCompactSupport w :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport w) hs
  have hi : Integrable w volume := hw.continuous.integrable_of_hasCompactSupport hc
  have hp : 0 < w 0 := expNegInvGlue.pos_of_pos (by simp)
  have hn : 0 ≤ w := fun _ => expNegInvGlue.nonneg _
  let M := ∫ t, w t
  have hM : 0 < M := integral_pos_of_integrable_nonneg_nonzero hw.continuous hi hn hp.ne'
  let χ := fun t => M⁻¹ * w t
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.mul hw
  have hχs : tsupport χ ⊆ closedBall 0 1 := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra h
    exact hy (by simp [χ,hw₀ y h])
  have hχi : (∫ t, χ t) = 1 := by
    unfold χ
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  refine ⟨χ,hχ,hχs,fun t => mul_nonneg (inv_nonneg.mpr hM.le) (hn t),
    mul_pos (inv_pos.mpr hM) hp,fun x y h => by simp [χ,w,h],hχi,?_⟩
  intro F hF x r hr
  let f := fun y => F (x - r • y)
  have hf : Continuous f := hF.1.comp (continuous_const.sub (continuous_id.const_smul r))
  have hb (s : ℝ) (hs : 0 < s) : (∫ y in ball 0 s, f y - F x) = 0 := by
    have he := Measure.setIntegral_comp_smul_of_pos volume (fun y => F (x-y) - F x)
      (ball 0 s) hr
    rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le,
      hF.2 _ _ (mul_pos hr hs), smul_zero] at he
    exact he
  have hz := integral_radial_smul_zero (hf.sub continuous_const) hb
    (hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hφ₀
  simp only [Pi.sub_apply] at hz
  have hz' : (∫ y, χ y • (f y - F x)) = 0 := by
    simp only [χ, w, mul_smul, integral_smul, hz, smul_zero]
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ) hχs
  have hi₁ : Integrable (fun y => χ y • f y) volume :=
    (hχ.continuous.smul hf).integrable_of_hasCompactSupport hcχ.smul_right
  have hi₂ : Integrable (fun y => χ y • F x) volume :=
    (hχ.continuous.smul continuous_const).integrable_of_hasCompactSupport hcχ.smul_right
  simp only [smul_sub] at hz'
  rw [integral_sub hi₁ hi₂, integral_smul_const,hχi,one_smul,sub_eq_zero] at hz'
  exact hz'.symm

variable {F : EuclideanSpace ℝ (Fin k) → ℂ}

/-- The translation-coordinate equation is equivalent to the usual unnormalized
ball-mean formula. -/
theorem ballMeanValue_iff (hF : Continuous F) :
    BallMeanValue F ↔ ∀ x, ∀ r : ℝ, 0 < r →
      (∫ y in ball x r, F y) = volume.real (ball x r) • F x := by
  have he (x : Y) (r : ℝ) :
      (∫ t in ball (0 : Y) r, F (x - t) - F x) = 0 ↔
        (∫ y in ball x r, F y) = volume.real (ball x r) • F x := by
    have ht : (∫ t in ball (0 : Y) r, F (x - t) - F x) =
        (∫ y in ball x r, F y - F x) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_sub_left_eq_self ((ball x r).indicator (fun y => F y - F x)) volume x]
      apply integral_congr_ae
      filter_upwards with t
      simp [Set.indicator,mem_ball]
    have hi : IntegrableOn F (ball x r) volume :=
      (hF.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall
    have hc : IntegrableOn (fun _ => F x) (ball x r) volume :=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall
    rw [ht, integral_sub hi hc, setIntegral_const, sub_eq_zero]
  exact ⟨fun h x r hr => (he x r).mp (h.2 x r hr),
    fun h => ⟨hF, fun x r hr => (he x r).mpr (h x r hr)⟩⟩

theorem BallMeanValue.smooth (h : BallMeanValue F) : SmoothMeanValue F := by
  obtain ⟨χ,hχ,hs,_,_,_,_,hm⟩ := exists_ball_kernel k
  refine ⟨h.1,χ,hχ,hs,fun R hR z => ?_⟩
  simpa only [smul_sub] using hm F h (R • z) R (zero_lt_one.trans_le hR)

theorem BallMeanValue.polynomial {d : ℕ} (h : BallMeanValue F)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M * (2 + ‖x‖)^d) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ x : Y, eval (fun j => (x j : ℂ)) P = F x :=
  h.smooth.polynomial hg

end KahlerRigidity.CheegerColding
