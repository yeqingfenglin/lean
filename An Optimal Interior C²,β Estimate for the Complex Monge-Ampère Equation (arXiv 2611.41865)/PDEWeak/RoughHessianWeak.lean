import PDEWeak.RoughHessianKernel

/-!
# Recovery of pointwise limits from translated smooth tests

For a bounded scalar sequence, suppose testing against any fixed bump in
the sequence converges to the corresponding term. A weak limit then has
exactly the given mollifications in the interior. Lebesgue differentiation
recovers convergence of the entire sequence there.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n


def kernel (j : ℕ) (x y : X) := (bump n j).normed volume (y-x)

theorem kernel_compact (j : ℕ) (x : X) : HasCompactSupport (kernel j x) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (bump n j).rOut)
    ((subset_tsupport _).trans (tsupport_mollifier_translate_subset volume (bump n j) x))

theorem kernel_contDiff (j : ℕ) (x : X) : ContDiff ℝ ∞ (kernel j x) :=
  (bump n j).contDiff_normed.comp (contDiff_id.sub contDiff_const)

theorem recover {v : ℕ → X → ℝ} (hc : ∀ j, Continuous (v j))
    (hb : ∀ j, ∀ y ∈ ball o (23/16), |v j y| ≤ B)
    (ht : ∀ j, ∀ z ∈ ball o (11/8),
      Tendsto (fun i => ∫ y, kernel j z y * v i y) atTop (𝓝 (v j z))) :
    ∃ w : X → ℝ, ∀ᵐ x ∂volume.restrict (ball o (11/8)),
      Tendsto (fun i => v i x) atTop (𝓝 (w x)) := by
  let O := ball o (23/16)
  let μ := (volume : Measure X).restrict O
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let F := Ultrafilter.of (atTop : Filter ℝ)
  let s (t : ℝ) (x : X) := B + v ⌊t⌋₊ x
  have hv : ∀ᶠ t in (F : Filter ℝ), AEStronglyMeasurable (s t) μ ∧
      ∀ᵐ x ∂μ, 0 ≤ s t x ∧ s t x ≤ 2*B := by
    filter_upwards with t
    refine ⟨(continuous_const.add (hc ⌊t⌋₊)).aestronglyMeasurable,?_⟩
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro y hy
    unfold s
    obtain ⟨hl,hu⟩ := abs_le.mp (hb ⌊t⌋₊ y hy)
    constructor <;> linarith
  obtain ⟨w,hi,_,hw⟩ := weak_bounded_limit F s hv
  have hJ : Integrable (O.indicator w) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hi
  have htest (j : ℕ) (z : X) (hz : z ∈ ball o (11/8)) :
      B + v j z = approx (O.indicator w) j z := by
    have hs : Function.support (kernel j z) ⊆ O :=
      (subset_tsupport _).trans (bump_support (by norm_num) hz j)
    have hφ := (kernel_contDiff j z).continuous
    have hsφ := kernel_compact j z
    have hF : (F : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
    have hleft : Tendsto (fun t => ∫ y, kernel j z y * s t y ∂μ)
        (F : Filter ℝ) (𝓝 (B+v j z)) := by
      have h := ((ht j z hz).comp (tendsto_nat_floor_atTop (α := ℝ))).mono_left hF
      refine (tendsto_const_nhds.add h).congr fun t => ?_
      change B + (∫ y, kernel j z y * v ⌊t⌋₊ y) = ∫ y in O, kernel j z y * s t y
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · have hm : ∫ y, kernel j z y = 1 := by
          unfold kernel
          rw [integral_sub_right_eq_self,(bump n j).integral_normed]
        simp_rw [s,mul_add]
        have hv' : Integrable (fun y => kernel j z y * v ⌊t⌋₊ y) volume :=
          (hφ.mul (hc ⌊t⌋₊)).integrable_of_hasCompactSupport hsφ.mul_right
        rw [integral_add ((hφ.integrable_of_hasCompactSupport hsφ).mul_const B) hv',
          integral_mul_const,hm,one_mul]
      intro y hy
      exact mul_eq_zero_of_left (by_contra fun h => hy (hs h)) _
    have he := tendsto_nhds_unique hleft (hw _ (hφ.memLp_of_hasCompactSupport hsφ))
    apply he.trans
    unfold approx mollify translationPairing
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ O
    · rw [indicator_of_mem hy,indicator_of_mem hy,mul_comm]
      rfl
    rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_mul]
  refine ⟨fun y => O.indicator w y - B,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_tendsto_mollify volume hJ.locallyIntegrable
      (1/32) (by norm_num))] with z hz ht
  have hlim : Tendsto (fun j => approx (O.indicator w) j z) atTop (𝓝 (O.indicator w z)) := ht
  refine (hlim.sub_const B).congr fun j => ?_
  rw [← htest j z hz,add_sub_cancel_left]

end PDEWeak.Rough
