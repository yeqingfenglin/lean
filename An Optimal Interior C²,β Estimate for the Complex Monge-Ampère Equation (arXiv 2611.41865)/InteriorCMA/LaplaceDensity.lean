import InteriorCMA.Distributional
import InteriorCMA.WeakLimit

/-!
# A bounded function representing the distributional Laplacian

Use one weak limit of the normalized Green errors. This produces a
single function representing the Laplacian on all compact tests, including
signed tests. No regularity theory for Poisson's equation is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Metric Set MeasureTheory Laplacian Filter PshLines
open scoped Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
open Annuli Density
variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ} {α K m L I C r : ℝ}

def LaplacianDensity (o : ComplexModel n) (r : ℝ) (u : ComplexModel n → ℝ) (B : ℝ) : Prop :=
  ∃ w : ComplexModel n → ℝ, MemLp w ∞ (volume.restrict (ball o r)) ∧
    (∀ᵐ x ∂volume.restrict (ball o r), 0 ≤ w x ∧ w x ≤ B) ∧
    ∀ f : ComplexModel n → ℝ, ContDiff ℝ 2 f → Function.support f ⊆ ball o r →
      (∫ x, u x * Δ f x) = ∫ x in ball o r, f x * w x

theorem laplacian_density (hu : Continuous u) (hr : r ≤ 2)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ ball o r,
      0 ≤ green u t x - u x ∧ green u t x - u x ≤ C*t^2) :
    LaplacianDensity o r u (8*((n:ℝ)+1)*C) := by
  let μ := (volume : Measure (ComplexModel n)).restrict (ball o r)
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hF : (F : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let B := 8*((n:ℝ)+1)
  have hB : 0 < B := by unfold B; positivity
  have hv : ∀ᶠ t in (F : Filter ℝ), AEStronglyMeasurable (normalized u t) μ ∧
      ∀ᵐ x ∂μ, 0 ≤ normalized u t x ∧ normalized u t x ≤ C := by
    apply Eventually.filter_mono hF
    filter_upwards [he, self_mem_nhdsWithin] with t hh ht
    have ht' : 0 < t := ht
    refine ⟨(((continuous_green hu ht'.le).sub hu).div_const _).aestronglyMeasurable,?_⟩
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro x hx
    exact ⟨div_nonneg (hh _ hx).1 (sq_nonneg t),
      (div_le_iff₀ (sq_pos_of_pos ht')).mpr (hh _ hx).2⟩
  obtain ⟨w,hi,hb,hw⟩ := weak_bounded_limit F (normalized u) hv
  have hp : ∀ᵐ x ∂μ, 0 ≤ B*w x ∧ B*w x ≤ B*C := by
    filter_upwards [hb] with x hx
    exact ⟨mul_nonneg hB.le hx.1, mul_le_mul_of_nonneg_left hx.2 hB.le⟩
  refine ⟨fun x => B*w x,MemLp.of_bound (hi.const_mul B).aestronglyMeasurable (B*C) ?_,hp,?_⟩
  · filter_upwards [hp] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  intro f hf hs
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o r)
    (hs.trans ball_subset_closedBall)
  have ht : Tendsto (fun t : ℝ => ∫ x in ball o r, f x * normalized u t x)
      (𝓝[>] 0) (𝓝 ((∫ x, u x * Δ f x) / B)) := by
    have h := wide_test_limit hu hf (hs.trans (ball_subset_ball hr)) (tendsto_green_second_complex hf)
    simp_rw [← mul_div_assoc] at h
    rw [integral_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp_rw [mul_div_assoc]
    rw [← integral_green_quotient_symm hf.continuous hc hu ht,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    intro x hx
    have hz : f x = 0 := Classical.byContradiction fun h => hx (hs h)
    exact mul_eq_zero_of_left hz _
  have heq := tendsto_nhds_unique (ht.mono_left hF)
    (hw f (hf.continuous.memLp_of_hasCompactSupport hc))
  simp_rw [mul_left_comm (f _) B]
  rw [integral_const_mul]
  exact (div_eq_iff hB.ne').mp heq |>.trans (mul_comm _ _)

/-- A uniform L∞ density on the ball used for the final cofactor estimate. -/
theorem laplacian_density_interior (o : ComplexModel n)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2) →
      GradientBound u (ball o 2) α K → Data o g m L → (∫ z in ball o 2, g z) ≤ I →
      (∀ p ∈ ball o (3/2), ChartInput 0 (zoom p (1/4) u) (pull p (1/4) (representative o g L))) →
      LaplacianDensity o (3/2) u (8*((n:ℝ)+1)*C) ∧
        ∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
          0 ≤ normalized u t z ∧ normalized u t z ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  have ha : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨B,hB,h⟩ := quadratic_small_scales o hn hα hα1 hK hm hL (rootUpper n (1/4) L I) ha
  refine ⟨B,hB,?_⟩
  intro u g hu hs grad data mass hin
  have hr := (data.toRootMean hm.le mass _).toBall ha hm
  have hh := h _ _ grad hr (fun p hp => data.chart hm mass ha hp hu (psh_submean_every_ball hs)
    grad (alpha_positive hn hα) ((hin p (by norm_num at hp; exact hp)).toAnalyticInput
      (grad.chart ha hp) (alpha_positive hn hα)))
  rw [show (2:ℝ)-2*(1/4)=3/2 by norm_num, show (1:ℝ)/4/2=1/8 by norm_num] at hh
  constructor
  · apply laplacian_density hu (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with t ht
    exact hh t ht.1 ht.2.le
  intro t ht ht' z hz
  obtain ⟨hl,hu'⟩ := hh t ht ht' z hz
  exact ⟨div_nonneg hl (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos ht)).mpr hu'⟩

end InteriorCMA
