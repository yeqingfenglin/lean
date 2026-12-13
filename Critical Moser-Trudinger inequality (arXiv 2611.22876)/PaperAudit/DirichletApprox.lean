import PolarBase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncation before two-point rearrangement

The primitive of a smooth transition removes a thin strip of values near
zero. Its derivative lies in the unit interval, so the zero extension to
the plane is continuously differentiable and costs no Dirichlet energy.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set KEBall
open scoped ContDiff Topology
namespace PaperAudit

private theorem cutoff_primitive {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      (∀ t, 0 ≤ t → t ≤ ε/2 → f t = 0) ∧
      (∀ t, 0 ≤ t → 0 ≤ f t) ∧
      (∀ t, 0 ≤ t → t ≤ f t + ε) ∧
      (∀ t, ‖deriv f t‖ ≤ 1) := by
  let g (t : ℝ) := Real.smoothTransition ((2*t-ε)/ε)
  let f (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  have hc : Continuous g :=
    Real.smoothTransition.continuous.comp
      (((continuous_const.mul continuous_id).sub continuous_const).div_const ε)
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : deriv f = g := funext fun t => (hd t).deriv
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    intervalIntegral.integral_nonneg ht (fun _ _ => Real.smoothTransition.nonneg _)
  refine ⟨f, contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, heq.symm ▸ hc⟩, ?_, hn, ?_, ?_⟩
  · intro t ht ht'
    have hz : (∫ s in (0 : ℝ)..t, g s) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) he.le)
    exact hz.trans (by simp)
  · intro t ht
    rcases le_total t ε with h | h
    · linarith [hn t ht]
    have htail : (∫ s in ε..t, g s) = t - ε := by
      calc
        _ = ∫ _ in ε..t, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le h] at hs
          exact Real.smoothTransition.one_of_one_le
            ((le_div_iff₀ he).mpr (by linarith [hs.1]))
        _ = _ := by simp
    have hadd : f ε + (t - ε) = f t := by
      rw [← htail]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε t)
    linarith [hn ε he.le]
  · intro t
    rw [heq, Real.norm_of_nonneg (show 0 ≤ g t from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

/-- Approximate the negative of a smooth zero-boundary potential by a
nonnegative C¹ test on the plane, preserving the available energy bound. -/
theorem good_approx {v : E 1 → ℝ} (hv : SmoothNear (closedUnitBall 1) v)
    (hneg : ∀ x ∈ closedUnitBall 1, v x ≤ 0)
    (hz : ∀ x ∈ unitSphere 1, v x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ L w, GoodTest L (Real.pi * (∫ x in unitBall 1, ‖fderiv ℝ v x‖^2 ∂volume0 1)) w ∧
      ∀ x ∈ unitBall 1, -v x ≤ w x + ε := by
  classical
  obtain ⟨f,hf,hzero,hn,hl,hd⟩ := cutoff_primitive he
  let w := (unitBall 1).indicator (f ∘ (-v))
  have hin (x : E 1) (hx : x ∈ unitBall 1) : w =ᶠ[𝓝 x] f ∘ (-v) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hout (x : E 1) (hx : x ∉ unitBall 1) : w =ᶠ[𝓝 x] fun _ => 0 := by
    have hx' : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
    rcases hx'.eq_or_lt with h | h
    · have hxS : x ∈ unitSphere 1 := mem_sphere_zero_iff_norm.mpr h.symm
      have hc := (hv.contDiffAt (sphere_subset_closedBall hxS)).continuousAt.neg
      have hlt : -v x < ε/2 := by rw [hz x hxS, neg_zero]; exact half_pos he
      filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
      by_cases hyB : y ∈ unitBall 1
      · rw [show w y = f (-v y) from indicator_of_mem hyB _]
        exact hzero _ (neg_nonneg.mpr (hneg y (ball_subset_closedBall hyB))) hy.le
      exact indicator_of_notMem hyB _
    · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact indicator_of_notMem (fun hyB => hy.not_ge (mem_ball_zero_iff.mp hyB).le) _
  have hC : ContDiff ℝ 1 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ unitBall 1
    · have hxv : ContDiffAt ℝ 1 (-v) x :=
        ((hv.contDiffAt (ball_subset_closedBall hx)).of_le (by simp)).neg
      exact (hf.contDiffAt.comp x hxv).congr_of_eventuallyEq (hin x hx)
    exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  have hd0 (x : E 1) (hx : x ∉ unitBall 1) : fderiv ℝ w x = 0 := by
    rw [(hout x hx).fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have hle (x : E 1) (hx : x ∈ unitBall 1) :
      ‖fderiv ℝ w x‖ ≤ ‖fderiv ℝ v x‖ := by
    have hxv := (hv.contDiffAt (ball_subset_closedBall hx)).differentiableAt (by simp)
    have hc := ((hf.differentiable one_ne_zero ((-v) x)).hasDerivAt.comp_hasFDerivAt x
      (show HasFDerivAt (-v) (-(fderiv ℝ v x)) x from hxv.hasFDerivAt.neg))
    rw [(hin x hx).fderiv_eq, hc.fderiv, norm_smul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd _)
  have hvc : ContinuousOn (fderiv ℝ v) (closedUnitBall 1) := fun x hx =>
    ((hv.contDiffAt hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hvc
  refine ⟨max L 0, w, ⟨hC, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ unitBall 1
    · rw [(hin x hx).self_of_nhds]
      exact hn _ (neg_nonneg.mpr (hneg x (ball_subset_closedBall hx)))
    exact (hout x hx).self_of_nhds.ge
  · intro x hx
    exact (hout x (fun h => hx.not_gt (mem_ball_zero_iff.mp h))).self_of_nhds
  · intro x
    by_cases hx : x ∈ unitBall 1
    · exact (hle x hx).trans ((hL x (ball_subset_closedBall hx)).trans (le_max_left _ _))
    rw [hd0 x hx, norm_zero]
    exact le_max_right _ _
  · have hwI : IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ 2) (unitBall 1) :=
      ((hC.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E 1) 1) |>.mono_set ball_subset_closedBall
    have hvI : IntegrableOn (fun x => ‖fderiv ℝ v x‖ ^ 2) (unitBall 1) :=
      ((hvc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    calc
      _ = ∫ x in unitBall 1, ‖fderiv ℝ w x‖ ^ 2 := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp [hd0 x hx]
      _ ≤ ∫ x in unitBall 1, ‖fderiv ℝ v x‖ ^ 2 :=
        setIntegral_mono_on hwI hvI measurableSet_ball fun x hx =>
          pow_le_pow_left₀ (norm_nonneg _) (hle x hx) _
      _ = _ := by
        rw [setIntegral_volume0]
        simp only [Nat.factorial_one, Nat.cast_one, pow_one]
        field_simp
  · intro x hx
    rw [(hin x hx).self_of_nhds]
    exact hl _ (neg_nonneg.mpr (hneg x (ball_subset_closedBall hx)))

end PaperAudit

#print axioms PaperAudit.good_approx
