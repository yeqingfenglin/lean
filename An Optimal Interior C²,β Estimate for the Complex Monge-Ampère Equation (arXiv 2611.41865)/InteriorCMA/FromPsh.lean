import InteriorCMA.PshSubmean
import InteriorCMA.Monotonicity
import InteriorCMA.SphericalComparison

/-!
# Submean comparisons from plurisubharmonicity

For a continuous potential, the local ball submean inequality implies
the distributional Laplacian inequality by duality with compact tests.
Corrected ball monotonicity with zero source and polar integration give
both comparisons used by the Green estimates.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Set MeasureTheory Filter Laplacian PshLines
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f u : E → ℝ} {o : E}

private theorem wide_test_outside (hf : Continuous f) (hs : Function.support f ⊆ ball o 2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {x : E} (hx : x ∉ closedBall o 3) :
    green f t x = 0 ∧ f x = 0 := by
  have hz : ∀ y ∈ closedBall x t, f y = 0 := by
    intro y hy
    by_contra hn
    have hm := mem_ball.mp (hs hn)
    rw [mem_closedBall, dist_comm] at hy
    exact hx (mem_closedBall.mpr (by linarith [dist_triangle x y o]))
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) : ballMean f s x = 0 := by
    rw [ballMean, setAverage_eq]
    have h0 : (∫ y in closedBall (0:E) 1, f (x + s • y)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun _ hy => hz _ (shifted_mem hs hy)
    rw [h0,smul_zero]
  exact ⟨le_antisymm
    (green_upper ht (radial_integrable hf _ _) fun s h => (he s h).le)
    (green_lower ht (radial_integrable hf _ _) fun s h => (he s h).ge),
    hz _ (mem_closedBall_self ht.le)⟩

/-- Transfer the pointwise Green quotient limit to an integral test. -/
theorem wide_test_limit (hu : Continuous u) (hf : ContDiff ℝ 2 f)
    (hs : Function.support f ⊆ ball o 2) {q : E → ℝ}
    (hl : ∀ x, Tendsto (fun t : ℝ => (green f t x - f x) / t^2) (𝓝[>] 0) (𝓝 (q x))) :
    Tendsto (fun t : ℝ => ∫ x, u x * ((green f t x - f x) / t^2))
      (𝓝[>] 0) (𝓝 (∫ x, u x * q x)) := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 2)
    (hs.trans ball_subset_closedBall)
  obtain ⟨K,_,hK⟩ := test_quotient_bound hf hc
  let b := (closedBall o 3).indicator (fun x => |u x| * K)
  have hi : Integrable b volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact (hu.abs.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply tendsto_integral_filter_of_dominated_convergence b _ _ hi
  · exact Eventually.of_forall fun x => (hl x).const_mul (u x)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hu.mul (((continuous_green hf.continuous (le_of_lt ht)).sub hf.continuous).div_const
      (t^2))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ closedBall o 3
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, show b x = _ from indicator_of_mem hx _]
      exact mul_le_mul_of_nonneg_left (hK t ht x) (abs_nonneg _)
    · obtain ⟨h₁,h₂⟩ := wide_test_outside hf.continuous hs ht (le_of_lt ht') hx
      simp [h₁,h₂,b,hx]



def BallSubmean (o : E) (u : E → ℝ) : Prop :=
  ∀ x : E, ∀ s : ℝ, 0 < s → closedBall x s ⊆ ball o 2 → u x ≤ ballMean u s x

theorem BallSubmean.distribution (h : BallSubmean o u) (hu : Continuous u) :
    Density.Lower o u 0 := by
  intro p hp hs hn
  have hc : HasCompactSupport p :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o 2)
      ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  obtain ⟨δ,hδ,hd⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_ball hs
  have hl := wide_test_limit hu (contDiff_infty.mp hp 2) ((subset_tsupport _).trans hs)
    (tendsto_green_second (contDiff_infty.mp hp 2))
  have h1 : 0 ≤ ∫ y, u y * ((Δ p) y / (4*((Module.finrank ℝ E:ℝ)+2))) := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [← integral_green_quotient_symm hp.continuous hc hu ht.1]
    apply integral_nonneg
    intro y
    by_cases hy : p y = 0
    · simp [hy]
    have hsub := (closedBall_subset_cthickening (subset_tsupport p hy) δ).trans hd
    have hpos : u y ≤ green u t y := by
      apply green_lower ht.1 (radial_integrable hu _ _)
      intro s hst
      exact h y s hst.1 ((closedBall_subset_closedBall (hst.2.trans ht.2).le).trans hsub)
    exact mul_nonneg (hn y) (div_nonneg (sub_nonneg.mpr hpos) (sq_nonneg _))
  simp_rw [← mul_div_assoc] at h1
  rw [integral_div] at h1
  rw [neg_zero,zero_mul,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (le_div_iff₀ (by positivity : 0 < 4*((Module.finrank ℝ E:ℝ)+2))).mp h1 |>
      fun e => by simpa only [zero_mul] using e
  intro y hy
  have hn : y ∉ tsupport p := fun h => hy (hs h)
  have hz : p =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  rw [(InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds]
  simp

theorem BallSubmean.comparisons [Nontrivial E] (h : BallSubmean o u) (hu : Continuous u)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1/2) (z : E) (hz : z ∈ closedBall o 1)
    (s : ℝ) (hs : s ∈ Ioo 0 t) :
    u z ≤ ballMean u s z ∧ ballMean u s z ≤ sphereMean u t z := by
  have hsub := interior_inclusion hz ht1
  have hi : IntegrableOn u (ball o 2) volume :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall o 2)).mono_set
      ball_subset_closedBall
  have hm (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) : ballMean u r z ≤ ballMean u t z := by
    simpa using (h.distribution hu).ball_mono hi le_rfl hr hrt hsub
  exact ⟨h _ s hs.1 ((closedBall_subset_closedBall hs.2.le).trans hsub),
    (hm _ hs.1 hs.2.le).trans (ball_le_sphere hu z ht hm)⟩

theorem psh_submean_every_ball {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}
    (hp : PlurisubharmonicOn (fun z => (u z : EReal)) (ball o 2)) :
    BallSubmean o u := by
  intro p s hs hb
  have h := PshLines.PSHD.real_ball_submean hp.discPshOn volume p hs hb
  have he : closedBall p s =ᵐ[(volume : Measure (ComplexModel n))] ball p s := by
    have hne : ∀ᵐ z ∂volume, z ∉ sphere p s := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere_of_ne_zero volume p hs.ne'
    filter_upwards [hne] with z hz
    simp only [mem_sphere] at hz
    exact propext (show dist z p ≤ s ↔ dist z p < s from
      ⟨fun h => lt_of_le_of_ne h hz, fun h => h.le⟩)
  have hpos := ENNReal.toReal_pos (measure_ball_pos volume p hs).ne' measure_ball_lt_top.ne
  rw [ballMean_eq_setAverage _ _ hs,setAverage_eq,smul_eq_mul,measureReal_def,
    measure_congr he, setIntegral_congr_set he, le_inv_mul_iff₀ hpos]
  exact h

end InteriorCMA
