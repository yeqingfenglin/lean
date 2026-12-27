import PDEWeak.RoughMixedTestGreen
import PDEWeak.RoughMixedPair
import PDEWeak.PullbackTests
import Mathlib.Topology.TietzeExtension

/-!
# From the distributional mixed trace inequality to its Green average

Apply the distributional inequality to a Green average of a nonnegative
test. Symmetry of the averaging operator and integration by parts move
the mixed trace onto the averaged potential. Continuity on both sides
then gives the pointwise inequality on every interior averaging ball.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Regularity
open scoped Topology ContDiff ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ} {o z : ComplexModel n} {u g φ F G : ComplexModel n → ℝ}
  {B t r : ℝ}
local notation "X" => ComplexModel n

/-- Uniform Lipschitz control of the continuous approximations passes to
the Green average of a bounded measurable function. -/
theorem continuous_bounded_green [NeZero n] (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 B) (ht : 0 < t) : Continuous (green g t) := by
  obtain ⟨h,hs,hb',hl⟩ := smooth_approx hg hb
  have hB : 0 ≤ B+1 := (hb 0).1.trans ((hb 0).2.trans (le_add_of_nonneg_right zero_le_one))
  have hc (j : ℕ) := (hs j).continuous
  have hlim := bounded_green_limit hc (C := B+1)
    (fun j x => ⟨(hb' j x).1.le,(hb' j x).2⟩) hl ht
  let C := (4*((Module.finrank ℝ X:ℝ)+1)/t) * (B+1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C,hC⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  refine le_of_tendsto ((hlim x).sub (hlim y)).abs (Eventually.of_forall fun j => ?_)
  exact green_lip (hc j) hB (fun w =>
    (abs_of_pos (hb' j w).1).trans_le (hb' j w).2) ht y x

/-- No values of the potential outside the enlarged closed ball affect
the two pairings. A continuous extension can thus be chosen just here. -/
theorem localized_green_symmetry [NeZero n] (hu : ContinuousOn u (closedBall z (t+r)))
    (ht : 0 < t) (hφ : Continuous φ) (hs : tsupport φ ⊆ ball z r) :
    (∫ y, green u t y * φ y) = ∫ y, u y * green φ t y := by
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq
    (show IsClosed (closedBall z (t+r)) from isClosed_closedBall)
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hu⟩
  have he (y : X) (hy : y ∈ closedBall z (t+r)) : u y = v y :=
    (DFunLike.congr_fun hv ⟨y,hy⟩).symm
  have hc : HasCompactSupport φ := (isCompact_closedBall z r).of_isClosed_subset
    (isClosed_tsupport φ) (hs.trans ball_subset_closedBall)
  calc
    _ = ∫ y, φ y * green v t y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [mul_comm]
      by_cases hy : y ∈ tsupport φ
      · have hloc : EqOn u v (closedBall y t) := by
          intro w hw
          apply he
          exact mem_closedBall.mpr (by
            linarith [dist_triangle w y z, mem_closedBall.mp hw, mem_ball.mp (hs hy)])
        rw [LLZPrepare.green_eq ht hloc]
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    _ = ∫ y, v y * green φ t y := integral_green_symm hφ hc v.continuous ht
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ tsupport (green φ t)
      · rw [he y (green_support hs ht hy)]
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

/-- A strict inequality of the opposite sign would persist on a ball
and be detected by a nonnegative smooth bump supported in that ball. -/
private theorem pointwise_of_nonneg_tests (hr : 0 < r) (hF : ContinuousAt F z)
    (hG : ContinuousAt G z)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball z r → (∀ y, 0 ≤ ψ y) →
      Integrable (fun y => F y * ψ y) volume ∧ Integrable (fun y => G y * ψ y) volume ∧
      (∫ y, F y * ψ y) ≤ ∫ y, G y * ψ y) :
    F z ≤ G z := by
  by_contra! hlt
  have hnear : ∀ᶠ y in 𝓝 z, G y < F y := hG.eventually_lt hF hlt
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds z hr) (show {y | G y < F y} ∈ 𝓝 z from hnear))
  let ψ : ContDiffBump z := ⟨δ/4, δ/2, by positivity, by linarith⟩
  have hs : tsupport ψ ⊆ ball z r ∩ {y | G y < F y} := by
    rw [ψ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hδ)).trans hsmall
  obtain ⟨hi,hj,hle⟩ := h ψ ψ.contDiff (hs.trans inter_subset_left) (fun _ => ψ.nonneg)
  let f (y : X) := F y * ψ y - G y * ψ y
  have hf : 0 ≤ f := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (show G y < F y from (hs hy).2).le ψ.nonneg)
    simp [f,image_eq_zero_of_notMem_tsupport hy]
  have hb : ball z ψ.rIn ⊆ Function.support f := by
    intro y hy
    have hy' : y ∈ tsupport ψ := by
      rw [ψ.tsupport_eq]
      exact ball_subset_closedBall (ball_subset_ball ψ.rIn_lt_rOut.le hy)
    change f y ≠ 0
    unfold f
    rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one, mul_one]
    exact (sub_pos.mpr (show G y < F y from (hs hy').2)).ne'
  have hpos : 0 < ∫ y, f y :=
    (integral_pos_iff_support_of_nonneg hf (hi.sub hj)).mpr
      ((measure_ball_pos volume z ψ.rIn_pos).trans_le (measure_mono hb))
  unfold f at hpos
  rw [integral_sub hi hj, sub_pos] at hpos
  exact hpos.not_ge hle

/-- Averaging the distributional mixed trace with the Green kernel
yields the classical mixed inequality at all interior averaging points.
The potential is only required to be C¹ inside the given domain. -/
theorem of_distribution [NeZero n] (hd : ContDiffOn ℝ 1 u (ball o 2))
    (hg : Measurable g) (hb : ∀ z, g z ∈ Icc 0 B)
    (h : ∀ M : Herm n, M.PosDef → M.det = 1 → ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ ball o 2 → (∀ z, 0 ≤ φ z) →
      (n:ℝ) * (∫ z, g z * φ z) ≤ ∫ z, u z * (M * complexHessian φ z).trace.re) :
    MixedEstimate o u g := by
  intro t ht z hz M hM hdet
  obtain ⟨r,hr,hi⟩ := (isCompact_closedBall z t).exists_cthickening_subset_open isOpen_ball hz
  rw [cthickening_closedBall hr.le ht.le, add_comm r t] at hi
  have hw : ContDiffOn ℝ 2 (green u t) (ball z r) := by
    intro y hy
    have hsub : closedBall y t ⊆ ball o 2 := by
      intro x hx
      exact hi (mem_closedBall.mpr (by
        linarith [dist_triangle x y z, mem_closedBall.mp hx, mem_ball.mp hy]))
    obtain ⟨w,hw,he⟩ := local_green_two hd ht hsub
    exact (hw.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  have hc : Continuous (fun A : Herm n => (M*A).trace.re) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
  refine pointwise_of_nonneg_tests (F := fun y => (n:ℝ) * green g t y)
    (G := fun y => (M * complexHessian (green u t) y).trace.re) hr
    (continuousAt_const.mul (continuous_bounded_green hg hb ht).continuousAt)
    (hc.continuousAt.comp (hessian_continuous_at (hw.contDiffAt (ball_mem_nhds z hr)))) ?_
  intro ψ hψ hs hnn
  have hcomp : HasCompactSupport ψ := (isCompact_closedBall z r).of_isClosed_subset
    (isClosed_tsupport ψ) (hs.trans ball_subset_closedBall)
  obtain ⟨h₁,he₁⟩ := green_dual hg hb hψ.continuous hcomp ht
  obtain ⟨h₂,_,he₂⟩ := trace_pair hM hw hψ hs
  obtain ⟨hT,hS⟩ := trace_test hM hψ
  have he₃ := localized_green_symmetry (hd.continuousOn.mono hi) ht hT (hS.trans hs)
  obtain ⟨hψ',hs',hnn',he₄⟩ := green_test hM hψ hs hnn ht
  simp only [mul_assoc (n:ℝ)]
  refine ⟨h₁.const_mul _, h₂, ?_⟩
  rw [integral_const_mul, he₁, he₂, he₃]
  simpa only [he₄] using h M hM hdet _ hψ' (hs'.trans hi) hnn'

end PDEWeak.RoughMixed
