import PDEWeak.RoughModelScalar
import PDEWeak.RoughModelRadial
import PDEWeak.RoughModelData
import PDEWeak.RoughPoissonEntry
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Distributional subharmonicity of the logarithmic density root

Translate the squared coordinate radius by positive quantities tending
to zero. Each translated function has nonnegative Laplacian on the
ball. A cutoff permits integration by parts on the ambient space, and
the uniform bound for the roots permits passage to the limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory Laplacian
open scoped Topology ContDiff
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel

variable {z : Space} {φ : Space → ℝ}

private theorem translated_smooth (j : ℕ) (hz : z ∈ ball 0 (21/10)) :
    ContDiffAt ℝ ∞ (smoothRoot (step j)) z := by
  have hp := add_pos_of_nonneg_of_pos (radial_nonneg z) (step_bounds j).1
  have hb : radial z + step j ≤ 5 := by
    nlinarith [radial_le z, norm_nonneg z, mem_ball_zero_iff.mp hz, (step_bounds j).2]
  exact (rootProfile_smooth hp hb).comp z (radial_smooth.add contDiff_const).contDiffAt

private theorem translated_lap (j : ℕ) (hz : z ∈ ball 0 2) :
    0 ≤ Δ (smoothRoot (step j)) z := by
  obtain ⟨hp,hb⟩ := inside hz j
  have hh : ContDiffAt ℝ 2 rootProfile (radial z + step j) :=
    (rootProfile_smooth hp hb).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  unfold smoothRoot
  rw [radial_laplacian hh]
  exact mul_nonneg (by norm_num) (rootProfile_positive hp hb (radial_nonneg z)
    (le_add_of_nonneg_right (step_bounds j).1.le))

private theorem translated_extension (j : ℕ) :
    ∃ v : Space → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      EqOn v (smoothRoot (step j)) (ball 0 2) := by
  let χ : ContDiffBump (0 : Space) := ⟨2,41/20,by norm_num,by norm_num⟩
  refine ⟨fun y => χ y * smoothRoot (step j) y,?_,χ.hasCompactSupport.mul_right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ ball (0 : Space) (21/10)
    · exact χ.contDiff.contDiffAt.mul (translated_smooth j hy)
    have hd : χ.rOut < dist y 0 := by
      change 41/20 < dist y 0
      rw [mem_ball,not_lt] at hy
      linarith
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto y).eventually
      (lt_mem_nhds hd)] with x hx
    change χ.rOut < dist x 0 at hx
    rw [χ.zero_of_le_dist hx.le,zero_mul]
  intro y hy
  change χ y * smoothRoot (step j) y = _
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

private theorem translated_pairing (j : ℕ) (hφ : ContDiff ℝ ∞ φ)
    (ht : tsupport φ ⊆ ball 0 2) (hφ₀ : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z in ball (0 : Space) 2, smoothRoot (step j) z * Δ φ z := by
  obtain ⟨v,hv,hc,he⟩ := translated_extension j
  have hφc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans (ht.trans ball_subset_closedBall))
  have h := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume)
    (hc.toSchwartzMap hv) (hφc.toSchwartzMap hφ)
  simp only [SchwartzMap.laplacian_apply] at h
  change (∫ z, v z * Δ φ z) = ∫ z, Δ v z * φ z at h
  have heq : (∫ z in ball (0 : Space) 2, smoothRoot (step j) z * Δ φ z) =
      ∫ z, v z * Δ φ z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Space) 2)
      (f := fun z => v z * Δ φ z) (by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport
          (mt (fun h => ht (RoughPoisson.support_lap φ h)) hz),mul_zero])]
    exact setIntegral_congr_fun measurableSet_ball fun z hz => by rw [he hz]
  rw [heq,h]
  apply integral_nonneg
  intro z
  change 0 ≤ Δ v z * φ z
  by_cases hz : φ z = 0
  · simp [hz]
  have hi := ht (subset_tsupport φ hz)
  have hg : v =ᶠ[𝓝 z] smoothRoot (step j) := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hi)
  rw [(InnerProductSpace.laplacian_congr_nhds hg).eq_of_nhds]
  exact mul_nonneg (translated_lap j hi) (hφ₀ z)

/-- The square root of the model density has nonnegative distributional Laplacian. -/
theorem root_lower : Lower (0 : Space) (root density) 0 := by
  intro φ hφ ht hφ₀
  rw [neg_zero,zero_mul]
  have hΔ := (RoughPoisson.smooth_lap hφ).continuous
  have hi : IntegrableOn (Δ φ) (ball (0 : Space) 2) volume :=
    (hΔ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hlim : Tendsto (fun j => ∫ z in ball (0 : Space) 2, smoothRoot (step j) z * Δ φ z)
      atTop (𝓝 (∫ z in ball (0 : Space) 2, root density z * Δ φ z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => 3 * ‖Δ φ z‖) _ (hi.norm.const_mul 3)
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have ha := inside hz j
      have hb := root_range ha.1.le ha.2
      rw [norm_mul,smoothRoot,Real.norm_of_nonneg (zero_le_one.trans hb.1)]
      exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hv : Continuous value := by unfold value; fun_prop
      rw [root_eq]
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hv.continuousAt.tendsto.comp (q_add_limit hz))).mul_const _
    intro j
    have hcont : ContinuousOn (smoothRoot (step j)) (ball 0 2) :=
      fun z hz => (translated_smooth j (ball_subset_ball (by norm_num) hz)).continuousAt.continuousWithinAt
    exact (hcont.mul hΔ.continuousOn).aestronglyMeasurable measurableSet_ball
  exact ge_of_tendsto hlim (Eventually.of_forall fun j => translated_pairing j hφ ht hφ₀)

end PDEWeak.RoughModel
