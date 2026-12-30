import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Disk replacements for potential theory on a complex curve

The Herglotz integral solves the Dirichlet problem in a disk. Real affine
barriers with quadratic boundary trace give continuity at each boundary
point. The same kernel gives Harnack, estimates for oscillation, and a
uniform approximation criterion for harmonicity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Filter Set Metric Real Complex InnerProductSpace
open scoped Topology ComplexConjugate

namespace KahlerRigidity.Liu.Disk

variable {u v : ℂ → ℝ} {x z : ℂ} {R : ℝ}

/-- Harmonic extension to an open disk, with the given values retained
on and outside its boundary circle. -/
def fill (R : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < R then
    (circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (u ζ : ℂ)) 0 R).re
  else u z

theorem fill_boundary (hx : x ∈ sphere (0:ℂ) R) : fill R u x = u x :=
  if_neg (mem_sphere_zero_iff_norm.mp hx).not_lt

theorem fill_harmonic (hu : ContinuousOn u (sphere 0 R)) :
    HarmonicOnNhd (fill R u) (ball 0 R) := by
  intro x hx
  have h : CircleIntegrable (fun z => (u z : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn hu).circleIntegrable (pos_of_mem_ball hx).le
  have he : fill R u =ᶠ[𝓝 x] fun z =>
      (circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (u ζ : ℂ)) 0 R).re := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact if_pos (mem_ball_zero_iff.mp hy)
  exact (harmonicAt_congr_nhds he).mpr
    ((analyticOnNhd_circleAverage_herglotzRieszKernel_smul h x hx).harmonicAt_re)

theorem fill_formula (hu : ContinuousOn u (sphere 0 R)) (hx : x ∈ ball (0:ℂ) R) :
    fill R u x = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 x) • u) 0 R := by
  rw [fill, if_pos (mem_ball_zero_iff.mp hx)]
  exact re_circleAverage_herglotzRieszKernel_smul (hu.circleIntegrable (pos_of_mem_ball hx).le) hx

theorem fill_mono (hu : ContinuousOn u (sphere 0 R)) (hv : ContinuousOn v (sphere 0 R))
    (hle : ∀ z ∈ sphere (0:ℂ) R, u z ≤ v z) (hx : x ∈ ball (0:ℂ) R) :
    fill R u x ≤ fill R v x := by
  rw [fill_formula hu hx,fill_formula hv hx]
  have hr := pos_of_mem_ball hx
  have hc := Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere hx)
  refine circleAverage_mono ((hu.circleIntegrable hr.le).continuousOn_smul hc)
    ((hv.circleIntegrable hr.le).continuousOn_smul hc) ?_
  rw [abs_of_pos hr]
  intro z hz
  have h := le_re_herglotzRieszKernel hz hx
  have hw := mem_ball_iff_norm.mp hx
  exact mul_le_mul_of_nonneg_left (hle z hz)
    ((div_nonneg (sub_nonneg.mpr hw.le) (by positivity)).trans h)

theorem fill_eq (hu : HarmonicOnNhd u (closedBall 0 R)) (_hx : x ∈ closedBall (0:ℂ) R) :
    fill R u x = u x := by
  by_cases h : x ∈ ball (0:ℂ) R
  · rw [fill_formula (hu.continuousOn.mono sphere_subset_closedBall) h]
    exact hu.circleAverage_re_herglotzRieszKernel_smul h
  exact if_neg (mt mem_ball_zero_iff.mpr h)

theorem fill_mono_closed (hu : ContinuousOn u (sphere 0 R)) (hv : ContinuousOn v (sphere 0 R))
    (hle : ∀ z ∈ sphere (0:ℂ) R, u z ≤ v z) (hx : x ∈ closedBall (0:ℂ) R) :
    fill R u x ≤ fill R v x := by
  rcases (mem_closedBall.mp hx).eq_or_lt with h|h
  · have hs := mem_sphere.mpr h
    rw [fill_boundary hs,fill_boundary hs]
    exact hle _ hs
  exact fill_mono hu hv hle h

private theorem barrier (hu : ContinuousOn u (sphere 0 R)) (hx : x ∈ sphere (0:ℂ) R)
    {a : ℝ} (ha : u x < a) :
    ∃ b : ℂ → ℝ, HarmonicOnNhd b (closedBall 0 R) ∧ b x = a ∧
      ∀ z ∈ sphere (0:ℂ) R, u z ≤ b z := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp ((hu x hx).eventually (gt_mem_nhds ha))
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn
    (hu.sub (continuousOn_const (c:=a)))
  let b (z : ℂ) := 2*R^2 - 2*((conj x)*z).re
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : b z = dist z x ^ 2 := by
    have hz' := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp hz)
    have hx' := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp hx)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hx' hz'
    simp only [b,dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    linarith only [hz',hx']
  let c := |M| / δ ^ 2
  refine ⟨fun z => a + c * b z,?_,by simp [hb x hx],?_⟩
  · intro z _
    have h : HarmonicAt b z := (harmonicAt_const _).sub
      ((show AnalyticAt ℂ (fun w => (conj x)*w) z from
        analyticAt_const.mul analyticAt_id).harmonicAt_re.const_smul (c:=2))
    exact (harmonicAt_const a).add (h.const_smul (c:=c))
  intro z hz
  change u z ≤ a + c * b z
  rw [hb z hz]
  have hc : 0 ≤ c := by unfold c; positivity
  rcases lt_or_ge (dist z x) δ with h|h
  · have hv : u z < a := hs ⟨mem_ball.mpr h,hz⟩
    exact hv.le.trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
  have ht : |u z - a| ≤ M := hM z hz
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) hc
  rw [show c * δ^2 = |M| from div_mul_cancel₀ _ (by positivity)] at hle
  linarith [(abs_le.mp ht).2,le_abs_self M]

theorem fill_continuous (hu : ContinuousOn u (sphere 0 R)) :
    ContinuousOn (fill R u) (closedBall 0 R) := by
  intro x hx
  rcases (mem_closedBall.mp hx).lt_or_eq with h|h
  · exact ((fill_harmonic hu).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball.mpr h))).continuousWithinAt
  have hs : x ∈ sphere (0:ℂ) R := mem_sphere.mpr h
  rw [ContinuousWithinAt,fill_boundary hs,tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,he,hle⟩ := barrier hu.neg hs (neg_lt_neg (show (a+u x)/2 < u x by linarith))
    have hlt : a < - b x := by rw [he]; linarith
    filter_upwards [self_mem_nhdsWithin,
      (hb.continuousOn.neg x hx).eventually (lt_mem_nhds hlt)] with z hz h
    have hle' := fill_mono_closed (hb.neg.continuousOn.mono sphere_subset_closedBall)
      hu (fun y hy => neg_le.mp (hle y hy)) hz
    rw [fill_eq hb.neg hz] at hle'
    exact lt_of_lt_of_le h hle'
  intro a ha
  obtain ⟨b,hb,he,hle⟩ := barrier hu hs (show u x < (a+u x)/2 by linarith)
  have hlt : b x < a := by rw [he];linarith
  filter_upwards [self_mem_nhdsWithin,
    (hb.continuousOn x hx).eventually (gt_mem_nhds hlt)] with z hz h
  have hle' := fill_mono_closed hu (hb.continuousOn.mono sphere_subset_closedBall) hle hz
  rw [fill_eq hb hz] at hle'
  exact lt_of_le_of_lt hle' h

/-- The two-sided Harnack inequality on a closed disk. -/
theorem harnack (hu : HarmonicOnNhd u (closedBall 0 R))
    (hp : ∀ z ∈ sphere (0:ℂ) R, 0 ≤ u z) (hx : x ∈ ball (0:ℂ) R) :
    (R - ‖x‖) / (R + ‖x‖) * u 0 ≤ u x ∧
      u x ≤ (R + ‖x‖) / (R - ‖x‖) * u 0 := by
  have hr := pos_of_mem_ball hx
  have huv : ContinuousOn u (sphere 0 |R|) := by
    rw [abs_of_pos hr]
    exact hu.continuousOn.mono sphere_subset_closedBall
  have hu' : HarmonicOnNhd u (closedBall 0 |R|) := by rwa [abs_of_pos hr]
  have hc := Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere hx)
  have hi := huv.circleIntegrable'.continuousOn_smul hc
  have hconst (a : ℝ) : CircleIntegrable (a • u) 0 R :=
    (continuousOn_const.smul huv).circleIntegrable'
  have hav (a : ℝ) : circleAverage (a • u) 0 R = a * u 0 := by
    rw [circleAverage_smul,hu'.circleAverage_eq,smul_eq_mul]
  have h₁ := circleAverage_mono (hconst ((R-‖x‖)/(R+‖x‖))) hi (by
    rw [abs_of_pos hr]
    intro z hz
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Function.comp_apply,herglotzRieszKernel_def,sub_zero] using le_re_herglotzRieszKernel hz hx) (hp z hz))
  have h₂ := circleAverage_mono hi (hconst ((R+‖x‖)/(R-‖x‖))) (by
    rw [abs_of_pos hr]
    intro z hz
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Function.comp_apply,herglotzRieszKernel_def,sub_zero] using re_herglotzRieszKernel_le hz hx) (hp z hz))
  rw [hav,hu.circleAverage_re_herglotzRieszKernel_smul hx] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- A uniform interior bound from the center value. -/
theorem harnack_half (hr : 0 < R) (hu : HarmonicOnNhd u (closedBall 0 R))
    (hp : ∀ z ∈ closedBall (0:ℂ) R, 0 ≤ u z) (hx : x ∈ closedBall (0:ℂ) (R/2)) :
    u x ≤ 3 * u 0 := by
  have hx' := mem_closedBall_zero_iff.mp hx
  have hlt : x ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine (harnack hu (fun z hz => hp z (sphere_subset_closedBall hz)) hlt).2.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (hp _ (mem_closedBall_self hr.le))
  exact (div_le_iff₀ (by linarith : 0 < R-‖x‖)).mpr (by linarith)

/-- A uniform modulus of continuity at the center. -/
theorem oscillation (hu : HarmonicOnNhd u (closedBall 0 R))
    {M : ℝ} (hp : ∀ z ∈ closedBall (0:ℂ) R, |u z| ≤ M)
    (hx : x ∈ ball (0:ℂ) R) :
    |u x - u 0| ≤ (2 * ‖x‖) / (R - ‖x‖) * (2*M) := by
  have hp₀ := abs_le.mp (hp 0 (mem_closedBall_self (pos_of_mem_ball hx).le))
  have h₁ := (harnack ((harmonicOnNhd_const M).add hu)
    (fun z hz => by
      change 0 ≤ M + u z
      linarith [(abs_le.mp (hp z (sphere_subset_closedBall hz))).1]) hx).2
  have h₂ := (harnack ((harmonicOnNhd_const M).sub hu)
    (fun z hz => sub_nonneg.mpr (abs_le.mp (hp z (sphere_subset_closedBall hz))).2) hx).2
  change M + u x ≤ _ * (M + u 0) at h₁
  change M - u x ≤ _ * (M - u 0) at h₂
  have ht : 0 < R - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  rw [show (R+‖x‖)/(R-‖x‖) = 1 + (2 * ‖x‖)/(R-‖x‖) by field_simp; ring] at h₁ h₂
  have ht' : 0 ≤ 2*‖x‖ / (R-‖x‖) := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hp₀.1 ht',
    mul_le_mul_of_nonneg_left hp₀.2 ht']

/-- The harmonic extension operator is a contraction for the uniform norm. -/
theorem fill_dist (hu : ContinuousOn u (sphere 0 R)) (hv : ContinuousOn v (sphere 0 R))
    {ε : ℝ} (he : ∀ z ∈ sphere (0:ℂ) R, |u z - v z| ≤ ε) (hx : x ∈ closedBall (0:ℂ) R) :
    |fill R u x - fill R v x| ≤ ε := by
  rcases (mem_closedBall.mp hx).eq_or_lt with h|h
  · have hs := mem_sphere.mpr h
    rw [fill_boundary hs,fill_boundary hs]
    exact he _ hs
  have hr := pos_of_mem_ball (mem_ball.mpr h)
  have hs (w : ℂ → ℝ) (hw : ContinuousOn w (sphere 0 R)) :
      fill R (w + fun _ => ε) x = fill R w x + ε := by
    have hxx : x ∈ ball (0:ℂ) R := mem_ball.mpr h
    rw [fill_formula (hw.add continuousOn_const) hxx,fill_formula hw hxx]
    have hc := Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere hxx)
    rw [smul_add,circleAverage_add ((hw.circleIntegrable hr.le).continuousOn_smul hc)
      ((continuousOn_const.circleIntegrable hr.le).continuousOn_smul hc),
      (harmonicOnNhd_const ε).circleAverage_re_herglotzRieszKernel_smul hxx]
  apply abs_le.mpr
  have h₁ := fill_mono_closed hu (hv.add (continuousOn_const (c:=ε)))
    (fun z hz => by
      change u z ≤ v z + ε
      linarith [(abs_le.mp (he z hz)).2]) hx
  have h₂ := fill_mono_closed hv (hu.add (continuousOn_const (c:=ε)))
    (fun z hz => by
      change v z ≤ u z + ε
      linarith [(abs_le.mp (he z hz)).1]) hx
  rw [hs v hv] at h₁
  rw [hs u hu] at h₂
  constructor <;> linarith

/-- Uniform approximation on a closed disk by harmonic functions makes
the limit harmonic in its interior. -/
theorem harmonic_of_approx (ha : ∀ ε : ℝ, 0 < ε → ∃ h : ℂ → ℝ,
    HarmonicOnNhd h (closedBall 0 R) ∧ ∀ z ∈ closedBall (0:ℂ) R, |u z - h z| ≤ ε) :
    HarmonicOnNhd u (ball 0 R) := by
  have hc : ContinuousOn u (closedBall 0 R) := by
    intro z hz
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨h,hh,hb⟩ := ha (ε/4) (by positivity)
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hh.continuousOn z hz)
      (ε/4) (by positivity)
    refine ⟨δ,hδ,fun y hy hy' => ?_⟩
    have h' := hd hy hy'
    rw [Real.dist_eq] at h' ⊢
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb z hz)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hb y hy)
    rw [abs_lt] at h' ⊢
    constructor <;> linarith
  have he (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : u z = fill R u z := by
    by_contra h
    have hp : 0 < |u z - fill R u z| := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨h,hh,hb⟩ := ha (|u z - fill R u z|/3) (by positivity)
    have h₁ := fill_dist (hc.mono sphere_subset_closedBall)
      (hh.continuousOn.mono sphere_subset_closedBall)
      (fun y hy => hb y (sphere_subset_closedBall hy)) hz
    rw [fill_eq hh hz] at h₁
    linarith only [hp,h₁,hb z hz,abs_sub_le (u z) (h z) (fill R u z),
      abs_sub_comm (fill R u z) (h z)]
  intro z hz
  exact (harmonicAt_congr_nhds
    ((isOpen_ball.eventually_mem hz).mono (fun y hy => he y (ball_subset_closedBall hy)))).mpr
      (fill_harmonic (hc.mono sphere_subset_closedBall) z hz)

end KahlerRigidity.Liu.Disk
