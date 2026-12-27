import InteriorCMA.Representative
import InteriorCMA.FromPsh
import InteriorCMA.MixedPositive
import InteriorCMA.GreenLocal

/-!
# Analytic hypotheses on a chart

Differentiation of Green averages and the gradient hypothesis give C² regularity.
The matrix inequalities recover positivity. The ordinary submean
inequalities follow from plurisubharmonicity. The distributional bound
on the density root provides its upper semicontinuous representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Set MeasureTheory Filter PshLines
open scoped Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian_isHermitian)
noncomputable section
namespace InteriorCMA

variable {n : ℕ} {o p : ComplexModel n} {u g : ComplexModel n → ℝ} {m L I a α K : ℝ}

structure AnalyticInput (o : ComplexModel n) (u g : ComplexModel n → ℝ) : Prop where
  comparison : StrictComparison o u (fun z => g z ^ n)
  mixed : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1, ∀ M : Herm n,
    M.PosDef → M.det = 1 → (n:ℝ) * green g t z ≤ (M * averageHessian u t z).trace.re
  trace_identity : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1,
    sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re

theorem AnalyticInput.toLaws [NeZero n] (h : AnalyticInput o u g)
    (hu : Continuous u) (hs : BallSubmean o u)
    (grad : GradientBound u (ball o 2) α K) (hα : 0 < α)
    (hc : ∀ z ∈ ball o 1, UpperSemicontinuousAt (fun z => g z ^ n) z)
    (hg : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1, 0 ≤ green g t z) :
    GreenLaws o u g := by
  refine ⟨hu,h.comparison,hc,fun t ht h1 z hz => grad.green_smooth hα ht h1 (ball_subset_closedBall hz),
    ?_,h.mixed,hs.comparisons hu,h.trace_identity⟩
  intro t ht h1 z hz
  exact mixed_positive (NeZero.pos n) (complexHessian_isHermitian (grad.green_smooth hα ht h1 hz))
    (hg t ht h1 z hz) (h.mixed t ht h1 z hz)

theorem BallSubmean.chart (h : BallSubmean o u)
    (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) : BallSubmean 0 (zoom p a u) := by
  intro z s hs hsub
  rw [ballMean_zoom]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (a^2)⁻¹)
  apply h _ _ (mul_pos ha hs)
  intro y hy
  let w := a⁻¹ • (y-p)
  have he : p + a • w = y := by
    unfold w
    rw [smul_inv_smul₀ ha.ne']
    abel
  have hw : w ∈ closedBall z s := by
    rw [mem_closedBall] at hy ⊢
    rw [← he,dist_add_left,dist_smul₀,Real.norm_of_nonneg ha.le] at hy
    exact le_of_mul_le_mul_left hy ha
  rw [← he]
  exact chart_inside hp (zoom_mem p ha (hsub hw))

open Density

theorem Density.Data.usc_pow {z : ComplexModel n} (h : Data o g m L)
    (hm : 0 ≤ m) (hz : z ∈ ball o 2) :
    UpperSemicontinuousAt (fun x => representative o g L x ^ n) z := by
  intro b hb
  let v := representative o g L z
  have hc : Continuous (fun r : ℝ => r^n) := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((hc.tendsto v).eventually (gt_mem_nhds hb))
  have hw : (v+δ/2)^n < b := by
    apply hd
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hδ)]
    linarith
  filter_upwards [h.usc hz (v+δ/2) (lt_add_of_pos_right v (half_pos hδ)),
    isOpen_ball.eventually_mem hz] with y hy hy'
  exact (pow_le_pow_left₀ (hm.trans (h.pointwise hy')) hy.le n).trans_lt hw

theorem Density.Data.chart [NeZero n] (h : Data o g m L)
    (hm : 0 < m) (hmass : (∫ z in ball o 2, g z) ≤ I)
    (ha : 0 < a) (hp : p ∈ ball o (2-2*a))
    (hu : Continuous u) (hs : BallSubmean o u)
    (grad : GradientBound u (ball o 2) α K) (hα : 0 < α)
    (hin : AnalyticInput 0 (zoom p a u) (pull p a (representative o g L))) :
    GreenLaws 0 (zoom p a u) (pull p a (representative o g L)) := by
  apply hin.toLaws (by unfold zoom; fun_prop) (hs.chart ha hp) (grad.chart ha hp) hα
  · intro z hz b hb
    have hx := chart_inside hp (zoom_mem p ha
      (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz))
    have hc : Continuous (fun y : ComplexModel n => p + a • y) := by fun_prop
    exact (hc.tendsto z).eventually (h.usc_pow hm.le hx b hb)
  intro t ht ht1 z hz
  have hr := ((h.toRootMean hm.le hmass a).toBall ha hm).chart ha hp
  exact hm.le.trans (hr.lower t ht ht1 z hz).1

end InteriorCMA
