import KahlerRigidity.LocalPSHBarrier
import PshLines.CircleMeanSecondOrder
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Smoothing by convolution in complex coordinates

Fubini preserves the submean inequality on each complex line. For smooth
functions the small-circle inequalities recover the actual Levi form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Metric PshLines
open scoped ContDiff Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH

variable {n : ℕ}

local notation "E" => (Fin n → ℂ)

open MeasureTheory ContinuousLinearMap Function
open scoped Convolution Real

variable {μ : Measure (Fin n → ℂ)} [μ.IsAddHaarMeasure]

private theorem circle_convolution {u k : E → ℝ} (hu : Continuous u)
    (hk : Continuous k) (hn : ∀ w, 0 ≤ k w)
    {S : Set E} (hs : IsCompact S) (hks : support k ⊆ S)
    {x v : E} {r : ℝ}
    (hmean : ∀ w ∈ S, u (x-w) ≤ Real.circleAverage
      (fun z : ℂ => u ((x-w) + z • v)) 0 r) :
    (k ⋆[lsmul ℝ ℝ, μ] u) x ≤ Real.circleAverage
      (fun z : ℂ => (k ⋆[lsmul ℝ ℝ, μ] u) (x + z • v)) 0 r := by
  let f := fun (w : E) (t : ℝ) => k w * u ((x-w) + circleMap 0 r t • v)
  have hc : Continuous (uncurry f) := by
    unfold f uncurry
    fun_prop
  have hi : Integrable (uncurry f)
      ((μ.restrict S).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (hs.prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hconv (y : E) : (k ⋆[lsmul ℝ ℝ, μ] u) y = ∫ w in S, k w * u (y-w) ∂μ := by
    change (∫ w, k w * u (y-w) ∂μ) = _
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have h : k w = 0 := not_ne_iff.mp (fun hn => hw (hks hn))
    rw [h,zero_mul]
  have he (t : ℝ) :
      (k ⋆[lsmul ℝ ℝ, μ] u) (x + circleMap 0 r t • v) = ∫ w in S, f w t ∂μ := by
    rw [hconv]
    apply integral_congr_ae
    filter_upwards with w
    unfold f
    rw [add_sub_right_comm]
  rw [hconv,Real.circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [he]
  rw [← integral_integral_swap hi,← integral_const_mul]
  have hi' : Integrable (fun w => k w * u (x-w)) (μ.restrict S) :=
    (hk.mul (hu.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact hs
  apply integral_mono_ae hi' (hi.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem hs.measurableSet] with w hw
  have h := mul_le_mul_of_nonneg_left (hmean w hw) (hn w)
  rw [Real.circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le,
    mul_left_comm,← integral_const_mul] at h
  exact h

private theorem levi_convolution {u k : E → ℝ} (hu : Continuous u)
    (hk : Continuous k) (hn : ∀ w, 0 ≤ k w)
    {S : Set E} (hs : IsCompact S) (hks : support k ⊆ S)
    (hsm : ContDiff ℝ ∞ (k ⋆[lsmul ℝ ℝ, μ] u))
    {U : Set E} (hu' : StrictOn u U) {x : E} {R : ℝ} (hR : 0 < R)
    (hsub : ∀ w ∈ S, closedBall (x-w) R ⊆ U) (v : E) :
    0 ≤ leviForm (k ⋆[lsmul ℝ ℝ, μ] u) x v := by
  let F := k ⋆[lsmul ℝ ℝ, μ] u
  have hline : ContDiff ℝ 2 (fun t : ℂ => F (x + t • v)) :=
    (hsm.of_le two_le_infty).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h : ∀ᶠ (r : ℝ) in 𝓝[>] (0:ℝ), ‖(r:ℂ) • v‖ < R := by
    have hc : Continuous (fun r : ℝ => ‖(r:ℂ) • v‖) := by fun_prop
    have h₀ : ‖((0:ℝ):ℂ) • v‖ < R := by simpa using hR
    exact nhdsWithin_le_nhds ((hc.continuousAt (x:=0)).eventually (gt_mem_nhds h₀))
  have hmean : ∀ᶠ r in 𝓝[>] (0:ℝ), F (x + (0:ℂ) • v) ≤
      Real.circleAverage (fun t : ℂ => F (x + t • v)) 0 r := by
    filter_upwards [h] with r hr
    rw [zero_smul,add_zero]
    exact circle_convolution hu hk hn hs hks (fun w hw => hu'.submean hu hr (hsub w hw))
  have he := (laplacian_complexLine_nonneg_iff (hsm.of_le two_le_infty) x v 0).mp
    (laplacian_nonneg_of_eventually_circleAverage_submean hline 0 hmean)
  simpa using he

/-- Smooth approximation on the concentric ball of one quarter radius.
The approximants are global smooth functions. Their Levi form is
nonnegative throughout the smaller ball. -/
theorem smooth_on_ball {a : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu : ContinuousOn u (closedBall a R)) (hs : StrictOn u (ball a R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ ball a (R/4),
      |F x - u x| < δ ∧ ∀ v, 0 ≤ leviForm F x v := by
  let g : C(↥(closedBall a R), ℝ) :=
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hu⟩
  obtain ⟨f,hf⟩ := g.exists_restrict_eq isClosed_closedBall
  have he (x : E) (hx : x ∈ closedBall a R) : f x = u x :=
    DFunLike.congr_fun hf ⟨x,hx⟩
  have hs' : StrictOn f (ball a R) := by
    intro x hx F hF hm
    apply hs x hx F hF
    filter_upwards [isOpen_ball.mem_nhds hx,hm] with z hz h
    simpa only [Pi.sub_apply,he z (ball_subset_closedBall hz),
      he x (ball_subset_closedBall hx)] using h
  have huc := (isCompact_closedBall a R).uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (δ/2) (half_pos hδ)
  let ρ := min d (R/4)
  have hρ : 0 < ρ := lt_min hd (by positivity)
  let k : ContDiffBump (0:E) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  let μ : Measure E := Measure.addHaar
  let F := k.normed μ ⋆[lsmul ℝ ℝ, μ] (f : E → ℝ)
  have hF : ContDiff ℝ ∞ F := k.hasCompactSupport_normed.contDiff_convolution_left _
    k.contDiff_normed f.continuous.locallyIntegrable
  refine ⟨F,hF,fun x hx => ?_⟩
  have hx' : x ∈ closedBall a R := mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have hρ' : ρ ≤ R/4 := min_le_right _ _
  constructor
  · have hc (y : E) (hy : y ∈ ball x k.rOut) : dist (f y) (f x) ≤ δ/2 := by
      have hy' : dist y x < ρ := mem_ball.mp hy
      have hy'' : y ∈ closedBall a R := mem_closedBall.mpr
        (by linarith [mem_ball.mp hx,dist_triangle y x a])
      exact (hclose y hy'' x hx' (hy'.trans_le (min_le_left _ _))).le
    rw [← he x hx',← Real.dist_eq]
    exact (k.dist_normed_convolution_le (μ:=μ) f.continuous.aestronglyMeasurable hc).trans_lt
      (half_lt_self hδ)
  · have hsub (w : E) (hw : w ∈ closedBall 0 ρ) : closedBall (x-w) (R/4) ⊆ ball a R := by
      intro z hz
      have hw' : dist (x-w) x ≤ ρ := by
        rw [dist_eq_norm_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
        simpa only [dist_zero_right] using mem_closedBall.mp hw
      apply mem_ball.mpr
      linarith [dist_triangle z (x-w) x,dist_triangle z x a,mem_closedBall.mp hz,mem_ball.mp hx]
    exact levi_convolution (R:=R/4) (μ:=μ) f.continuous (k.contDiff_normed (n:=1)).continuous k.nonneg_normed
      (isCompact_closedBall 0 ρ) (k.support_normed_eq.subset.trans ball_subset_closedBall)
      hF hs' (by positivity) hsub

end KahlerRigidity.Liu.ParallelComplexStructure.LocalPSH
