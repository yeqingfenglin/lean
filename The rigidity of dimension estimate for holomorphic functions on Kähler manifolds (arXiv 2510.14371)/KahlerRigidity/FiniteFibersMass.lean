import KahlerRigidity.FiniteFibersTest
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Translation invariance on the occupied part of a branch

When the distributional derivative of a measure vanishes on a ball,
its integrals against sufficiently small translates of a bump are
constant there.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_supp {ρ : E → ℝ} {δ : ℝ} (h : Function.support ρ = ball 0 δ) (x : E) :
    Function.support (fun y => ρ (y - x)) = ball x δ := by
  ext y
  change y - x ∈ Function.support ρ ↔ _
  rw [h,mem_ball,dist_zero_right,mem_ball,dist_eq_norm_sub]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_supp' {ρ : E → ℝ} {δ : ℝ} (h : Function.support ρ = ball 0 δ) (x : E) :
    tsupport (fun y => ρ (y - x)) ⊆ closedBall x δ := by
  rw [tsupport,shift_supp h]
  exact closure_ball_subset_closedBall

omit [MeasurableSpace E] [BorelSpace E] in
private theorem shift_compact {ρ : E → ℝ} {δ : ℝ} (h : Function.support ρ = ball 0 δ) (x : E) :
    HasCompactSupport (fun y => ρ (y - x)) := by
  let _ := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) (shift_supp' h x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_derivative {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x y : E) :
    fderiv ℝ (fun t => ρ (t - x)) y = fderiv ℝ ρ (y - x) := by
  have h := ((hρ.differentiable (by simp) _).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x)).fderiv
  simpa using! h

section
variable [IsLocallyFiniteMeasure μ]

private theorem shift_mass_derivative {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {δ : ℝ} (h : Function.support ρ = ball 0 δ) (x : E) :
    HasFDerivAt (fun z => ∫ y, ρ (y - z) ∂μ)
      (-(∫ y, fderiv ℝ (fun t => ρ (t - x)) y ∂μ)) x := by
  let _ := FiniteDimensional.proper ℝ E
  simp_rw [shift_derivative hρ]
  rw [← integral_neg]
  have hd := hρ.continuous_fderiv (by simp)
  have he (z : E) : Continuous (fun y => ρ (y - z)) :=
    hρ.continuous.comp (continuous_id.sub continuous_const)
  let S := closedBall x (δ + 1)
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) δ).exists_bound_of_continuousOn hd.continuousOn
  have hi : IntegrableOn (fun _ => |C|) S μ := integrableOn_const hs.measure_lt_top.ne
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => ρ (y - z)) (F' := fun z y => - fderiv ℝ ρ (y - z))
    (closedBall_mem_nhds x one_pos) (Eventually.of_forall fun z => (he z).aestronglyMeasurable)
    ((he x).integrable_of_hasCompactSupport (shift_compact h x))
    ((hd.comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable)
    ?_ (hi.integrable_indicator hs.measurableSet) ?_
  · refine Eventually.of_forall fun y z hz => ?_
    rw [norm_neg]
    by_cases hy : y - z ∈ closedBall (0:E) δ
    · have hys : y ∈ S := by
        rw [mem_closedBall,dist_zero_right,← dist_eq_norm_sub] at hy
        exact mem_closedBall.mpr ((dist_triangle y z x).trans (add_le_add hy (mem_closedBall.mp hz)))
      rw [indicator_of_mem hys]
      exact (hC _ hy).trans (le_abs_self _)
    · have hsub : tsupport (fderiv ℝ ρ) ⊆ closedBall 0 δ :=
        (tsupport_fderiv_subset ℝ).trans (by rw [tsupport,h]; exact closure_ball_subset_closedBall)
      rw [image_eq_zero_of_notMem_tsupport (fun hn => hy (hsub hn)),norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  · refine Eventually.of_forall fun y z _ => ?_
    have H := ((hρ.differentiable (by simp) (y-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜:=ℝ) z).const_sub y))
    simpa using! H

theorem shift_mass_const {A : Set E}
    (hzero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A →
      (∫ t, fderiv ℝ φ t ∂μ) = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {δ : ℝ} (h : Function.support ρ = ball 0 δ) {x : E} {r : ℝ}
    (hr : closedBall x (δ+r) ⊆ A) {y z : E} (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    (∫ t, ρ (t-y) ∂μ) = ∫ t, ρ (t-z) ∂μ := by
  have H (w) (hw : w ∈ ball x r) :
      HasFDerivAt (fun a => ∫ t, ρ (t-a) ∂μ) (0 : E →L[ℝ] ℝ) w := by
    have hsub : tsupport (fun t => ρ (t - w)) ⊆ A := by
      refine (shift_supp' h w).trans (fun t ht => hr (mem_closedBall.mpr ?_))
      exact (dist_triangle t w x).trans (add_le_add (mem_closedBall.mp ht) (mem_ball.mp hw).le)
    have hm := shift_mass_derivative (μ := μ) hρ h w
    rw [hzero (fun t => ρ (t-w)) (hρ.comp (contDiff_id.sub contDiff_const)) (shift_compact h w) hsub,neg_zero] at hm
    exact hm
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun w hw => (H w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (H w hw).fderiv) hy hz

end


variable [μ.IsAddHaarMeasure]

/-- A nonempty open portion of a connected target with stationary
restriction of additive Haar measure has null complement there. -/
theorem stationary_open_full {A U : Set E} (ho : IsOpen A) (hc : IsPreconnected A)
    (hu : IsOpen U) (hn : (A ∩ U).Nonempty)
    (hzero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ A →
      (∫ t in U, fderiv ℝ φ t ∂μ) = 0) : μ (A \ U) = 0 := by
  let ν := μ.restrict Uᶜ
  let V := ν.supportᶜ
  have hv : IsOpen V := (Measure.isClosed_support (μ := ν)).isOpen_compl
  have hV : A ⊆ V := by
    apply hc.subset_of_closure_inter_subset hv
    · obtain ⟨x,hx,hxu⟩ := hn
      refine ⟨x,hx,Measure.notMem_support_iff_exists.mpr ⟨U,hu.mem_nhds hxu,?_⟩⟩
      simp [ν,Measure.restrict_apply hu.measurableSet]
    rintro x ⟨hx,hA⟩
    obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hA)
    obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x (half_pos hR))
    obtain ⟨T,hT,ht⟩ := Measure.notMem_support_iff_exists.mp (show y ∉ ν.support from hyV)
    obtain ⟨r,hr,hyr⟩ := Metric.mem_nhds_iff.mp hT
    let δ := min r (R/2)
    have hδ : 0 < δ := lt_min hr (half_pos hR)
    obtain ⟨ρ,hs,hρ,hnn⟩ := (isOpen_ball (x:=(0:E)) (ε:=δ)).exists_contDiff_support_eq (n:=⊤)
    have hnonneg (z : E) : 0 ≤ (fun t => ρ (t-z)) := fun t => (hnn (mem_range_self (t-z))).1
    have hI (z : E) : Integrable (fun t => ρ (t-z)) μ :=
      (hρ.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (shift_compact hs z)
    have he : (∫ t, ρ (t-x) ∂ν) = ∫ t, ρ (t-y) ∂ν := by
      unfold ν
      rw [setIntegral_compl hu.measurableSet (hI x),setIntegral_compl hu.measurableSet (hI y),
        integral_sub_right_eq_self ρ x,integral_sub_right_eq_self ρ y]
      congr 1
      exact shift_mass_const hzero hρ hs
        ((closedBall_subset_closedBall (by dsimp [δ]; linarith [min_le_right r (R/2)])).trans hb)
        (mem_ball_self (half_pos hR)) hy
    have hnx : ν (ball x δ) = 0 := by
      apply nonpos_iff_eq_zero.mp
      by_contra! hp
      have hpos := (integral_pos_iff_support_of_nonneg (hnonneg x)
        ((hI x).integrableOn (s := Uᶜ))).mpr (by rw [shift_supp hs]; exact hp)
      change 0 < ∫ t, ρ (t-x) ∂ν at hpos
      rw [he] at hpos
      have hpy := (integral_pos_iff_support_of_nonneg (hnonneg y)
        ((hI y).integrableOn (s := Uᶜ))).mp hpos
      rw [shift_supp hs] at hpy
      exact hpy.not_ge ((measure_mono ((ball_subset_ball (min_le_left r (R/2))).trans hyr)).trans_eq ht)
    exact Measure.notMem_support_iff_exists.mpr ⟨_,ball_mem_nhds x hδ,hnx⟩
  have h := measure_mono_null hV (Measure.measure_compl_support (μ := ν))
  unfold ν at h
  rw [Measure.restrict_apply ho.measurableSet] at h
  exact h


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
