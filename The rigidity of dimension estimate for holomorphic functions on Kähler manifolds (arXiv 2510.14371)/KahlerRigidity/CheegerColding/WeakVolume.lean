import KahlerRigidity.CheegerColding.Coordinates
import KahlerRigidity.CheegerColding.Measured
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From local weak convergence to ball averages

We normalize the measures once, using the ball of radius one about the
moving basepoint. Upper and lower continuous cutoffs absorb the metric
distortion at the boundary of any fixed ball. The limiting sphere has
zero Euclidean volume, so the two bounds have the same limit.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {k : ℕ}


/-- Weak convergence on every fixed ambient ball, tested strictly in its
interior. Only the unit ball at the basepoint is used for normalization. -/
def WeakVolume (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) (μ : Measure X) (a : ℕ → X → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ G : EuclideanSpace ℝ (Fin k) → ℝ, Continuous G → tsupport G ⊆ ball 0 L →
    Tendsto (fun i => (μ.real (D.sourceBall i 0 1))⁻¹ *
      ∫ y in D.sourceBall i 0 L, G (a i y) ∂μ) atTop
      (𝓝 ((volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ * ∫ z, G z))

def cutoff (x : EuclideanSpace ℝ (Fin k)) (r s : ℝ) (m : ℕ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  max 0 (min 1 ((r - dist z x) * ((m : ℝ)+1) + s))

theorem cutoff_range (x : EuclideanSpace ℝ (Fin k)) (r s : ℝ) (m : ℕ) (z : EuclideanSpace ℝ (Fin k)) :
    0 ≤ cutoff x r s m z ∧ cutoff x r s m z ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem cutoff_zero (x : EuclideanSpace ℝ (Fin k)) (r s : ℝ) (m : ℕ) (z : EuclideanSpace ℝ (Fin k)) (hs : s ≤ 2)
    (hz : z ∉ closedBall x (r+2)) : cutoff x r s m z = 0 := by
  simp only [mem_closedBall, not_le] at hz
  unfold cutoff
  exact max_eq_left (min_le_of_right_le (by
    linarith [mul_nonpos_of_nonpos_of_nonneg (show r - dist z x ≤ 0 by linarith)
      (Nat.cast_nonneg (α := ℝ) m)]))

theorem cutoff_support (x : EuclideanSpace ℝ (Fin k)) (r s : ℝ) (m : ℕ) (hs : s ≤ 2) (G : EuclideanSpace ℝ (Fin k) → ℝ) :
    tsupport (fun z => cutoff x r s m z * G z) ⊆ ball 0 (2 + ‖x‖ + r + 1) := by
  have hsub : tsupport (fun z => cutoff x r s m z * G z) ⊆ closedBall x (r+2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hnot
    exact hz (by dsimp only; rw [cutoff_zero x r s m z hs hnot, zero_mul])
  intro z hz
  have hm := mem_closedBall.mp (hsub hz)
  apply mem_ball.mpr
  have ht := dist_triangle z x 0
  rw [dist_zero_right x] at ht
  linarith

private theorem cutoff_tendsto (x : EuclideanSpace ℝ (Fin k)) (r s : ℝ) {z : EuclideanSpace ℝ (Fin k)} (hz : z ∉ sphere x r)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) :
    Tendsto (fun m => cutoff x r s m z * G z) atTop (𝓝 ((ball x r).indicator G z)) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  rcases lt_or_gt_of_ne (show dist z x ≠ r from hz) with h | h
  · rw [Set.indicator_of_mem (mem_ball.mpr h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ht.const_mul_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop (1-s))]
      with m hm
    rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
  · rw [Set.indicator_of_notMem (show z ∉ ball x r from h.not_gt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ht.const_mul_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop s)]
      with m hm
    rw [cutoff, max_eq_left (min_le_of_right_le (by linarith)), zero_mul]

theorem cutoff_integral (x : EuclideanSpace ℝ (Fin k)) {r s : ℝ} (hr : 0 < r) (hs : s ≤ 2)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) :
    Tendsto (fun m => ∫ z, cutoff x r s m z * G z) atTop (𝓝 (∫ z in ball x r, G z)) := by
  let K := closedBall x (r+2)
  have hint : Integrable (K.indicator fun z => ‖G z‖) volume :=
    (hG.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    Continuous.aestronglyMeasurable (by unfold cutoff; fun_prop)) hint ?_ ?_
  · intro m
    filter_upwards with z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_of_nonneg (cutoff_range ..).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range ..).2
    · rw [Set.indicator_of_notMem hz, cutoff_zero x r s m z hs hz, zero_mul, norm_zero]
  · have ha : ∀ᵐ z ∂volume, z ∉ sphere x r :=
      ae_iff.mpr (by
        simp only [not_not, Set.ofPred_mem_eq]
        exact Measure.addHaar_sphere_of_ne_zero volume x hr.ne')
    exact ha.mono fun _ hz => cutoff_tendsto x r s hz G

variable [OpensMeasurableSpace X] (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))

/-- A fixed measurable choice, independent of the volume measure and test function. -/
def coordinates (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) : ℕ → X → EuclideanSpace ℝ (Fin k) :=
  Classical.choose (measurable_projections D)

theorem coordinates_measurable (i : ℕ) : Measurable (D.coordinates i) :=
  (Classical.choose_spec (measurable_projections D)).1 i

theorem coordinates_close (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ y : X, dist (D.center i) y ≤ D.scale i * R →
      ‖D.coordinates i y‖ ≤ R + 1 ∧ dist y (D.sample i (D.coordinates i y)) < D.scale i * δ :=
  (Classical.choose_spec (measurable_projections D)).2 R hR δ hδ

theorem coordinate_dist (x : EuclideanSpace ℝ (Fin k)) {L δ : ℝ} (hL : 0 < L) (hx : ‖x‖ ≤ L)
    (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall i 0 L,
      |dist y (D.sample i x) / D.scale i - dist (D.coordinates i y) x| ≤ δ := by
  filter_upwards [D.coordinates_close L hL (δ/2) (half_pos hδ),
    D.approx (L+1) (by positivity) (δ/2) (half_pos hδ)] with i hi hi'
  intro y hy
  have hd := D.pos i
  have hdy : dist (D.center i) y ≤ D.scale i * L :=
    (dist_comm _ _).trans_le (mem_ball.mp hy).le
  obtain ⟨hz, hzy⟩ := hi y hdy
  rw [mul_comm, ← div_lt_iff₀ hd] at hzy
  have ha := abs_le.mp (hi'.distortion (D.coordinates i y) x
    (by simpa using hz) (by rw [dist_zero_right]; linarith))
  have hb := div_le_div_of_nonneg_right
    (dist_triangle y (D.sample i (D.coordinates i y)) (D.sample i x)) hd.le
  have hc := div_le_div_of_nonneg_right
    (dist_triangle_left (D.sample i (D.coordinates i y)) (D.sample i x) y) hd.le
  rw [add_div] at hb hc
  exact abs_le.mpr ⟨by linarith only [ha.1, hzy, hc], by linarith only [ha.2, hzy, hb]⟩

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem source_subset (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    ∀ᶠ i in atTop, D.sourceBall i x r ⊆ D.sourceBall i 0 (2 + ‖x‖ + r + 1) := by
  filter_upwards [D.bounds x] with i hi
  apply ball_subset_ball'
  change D.scale i * r + dist (D.sample i x) (D.center i) ≤ _
  rw [dist_comm, mul_add, mul_add]
  linarith [D.pos i]

variable {μ : Measure X}

theorem coord_integrable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) {G : EuclideanSpace ℝ (Fin k) → B} (hG : Continuous G) :
    ∀ᶠ i in atTop, IntegrableOn (fun y => G (D.coordinates i y)) (D.sourceBall i x r) μ := by
  let L := 2 + ‖x‖ + r + 1
  obtain ⟨B',hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (L+1)).exists_bound_of_continuousOn
    hG.continuousOn
  filter_upwards [D.source_subset x r, D.coordinates_close L (by unfold L; positivity)
    1 zero_lt_one] with i hi hi'
  have hv : μ (D.sourceBall i x r) ≠ ⊤ := hf _ _ (mul_pos (D.pos _) hr)
  let : IsFiniteMeasure (μ.restrict (D.sourceBall i x r)) := ⟨by simpa using hv.lt_top⟩
  refine Integrable.of_bound (hG.measurable.comp (D.coordinates_measurable i)).aestronglyMeasurable
    B' ((ae_restrict_mem (show MeasurableSet (D.sourceBall i x r) from measurableSet_ball)).mono ?_)
  intro y hy
  have hdy : dist (D.center i) y ≤ D.scale i * L :=
    (dist_comm _ _).trans_le (mem_ball.mp (hi hy)).le
  exact hB _ (by simpa [mem_closedBall] using (hi' y hdy).1)


theorem source_squeeze (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hn : ∀ z, 0 ≤ G z)
    (m : ℕ) :
    ∀ᶠ i in atTop,
      (∫ y in D.sourceBall i 0 (2+‖x‖+r+1),
        cutoff x r (-1) m (D.coordinates i y) * G (D.coordinates i y) ∂μ) ≤
      (∫ y in D.sourceBall i x r, G (D.coordinates i y) ∂μ) ∧
      (∫ y in D.sourceBall i x r, G (D.coordinates i y) ∂μ) ≤
      ∫ y in D.sourceBall i 0 (2+‖x‖+r+1),
        cutoff x r 2 m (D.coordinates i y) * G (D.coordinates i y) ∂μ := by
  let L := 2 + ‖x‖ + r + 1
  have hL : 0 < L := by unfold L; positivity
  have hδ : 0 < (m : ℝ)+1 := by positivity
  have hc (s : ℝ) : Continuous (fun z => cutoff x r s m z * G z) := by unfold cutoff; fun_prop
  filter_upwards [D.source_subset x r, D.coordinate_dist x hL (by unfold L; linarith)
    (show 0 < 1 / ((m : ℝ)+1) by positivity),
    D.coord_integrable hf 0 hL (hc (-1)), D.coord_integrable hf 0 hL (hc 2),
    D.coord_integrable hf x hr hG] with i hi hd iminus iplus ig
  let U := D.sourceBall i 0 L
  let V := D.sourceBall i x r
  let F := fun y => G (D.coordinates i y)
  have hU : MeasurableSet U := measurableSet_ball
  have hV : MeasurableSet V := measurableSet_ball
  have hu : IntegrableOn (V.indicator F) U μ :=
    (ig.integrable_indicator hV).integrableOn
  have hint : (∫ y in U, V.indicator F y ∂μ) = ∫ y in V, G (D.coordinates i y) ∂μ := by
    rw [setIntegral_indicator hV, Set.inter_eq_right.mpr hi]
  have hdist (y : X) : y ∈ V ↔ dist y (D.sample i x) / D.scale i < r := by
    rw [div_lt_iff₀ (D.pos i), mul_comm]
    exact mem_ball
  rw [← hint]
  constructor
  · refine setIntegral_mono_on iminus hu hU fun y hy => ?_
    by_cases h : y ∈ V
    · rw [Set.indicator_of_mem h]
      exact mul_le_of_le_one_left (hn _) (cutoff_range ..).2
    · have hge := le_of_not_gt (mt (hdist y).mpr h)
      have he := (abs_le.mp (hd y hy)).2
      have he' : (r - dist (D.coordinates i y) x) * ((m : ℝ)+1) ≤ 1 :=
        (le_div_iff₀ hδ).mp (by linarith)
      rw [Set.indicator_of_notMem h, cutoff, max_eq_left (min_le_of_right_le (by linarith)),
        zero_mul]
  · refine setIntegral_mono_on hu iplus hU fun y hy => ?_
    by_cases h : y ∈ V
    · have hlt := (hdist y).mp h
      have he := (abs_le.mp (hd y hy)).1
      have he' : (dist (D.coordinates i y) x - r) * ((m : ℝ)+1) ≤ 1 :=
        (le_div_iff₀ hδ).mp (by linarith)
      rw [Set.indicator_of_mem h, cutoff, min_eq_left (by linarith), max_eq_right zero_le_one,
        one_mul]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (cutoff_range ..).1 (hn _)

private theorem positive_integral (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : D.WeakVolume μ D.coordinates)
    (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    Tendsto (fun i => (μ.real (D.sourceBall i 0 1))⁻¹ *
      ∫ y in D.sourceBall i x r, G (D.coordinates i y) ∂μ) atTop
      (𝓝 ((volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ * ∫ z in ball x r, G z)) := by
  let c := (volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹
  have htest (m : ℕ) (s : ℝ) (hs : s ≤ 2) :=
    hw (2 + ‖x‖ + r + 1) (by positivity) (fun z => cutoff x r s m z * G z)
      (by unfold cutoff; fun_prop) (cutoff_support x r s m hs G)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨m, hm⟩ := (((cutoff_integral x hr (by norm_num : (-1 : ℝ) ≤ 2) hG).const_mul c).eventually
       (lt_mem_nhds ha)).exists
    filter_upwards [(htest m (-1) (by norm_num)).eventually (lt_mem_nhds hm),
      D.source_squeeze hf x hr hG hn m] with i hi he
    exact hi.trans_le (mul_le_mul_of_nonneg_left he.1 (by positivity))
  · intro a ha
    obtain ⟨m, hm⟩ := (((cutoff_integral x hr (le_refl 2) hG).const_mul c).eventually
       (gt_mem_nhds ha)).exists
    filter_upwards [(htest m 2 le_rfl).eventually (gt_mem_nhds hm),
      D.source_squeeze hf x hr hG hn m] with i hi he
    exact (mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_lt hi

theorem real_integral (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : D.WeakVolume μ D.coordinates)
    (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) :
    Tendsto (fun i => (μ.real (D.sourceBall i 0 1))⁻¹ *
      ∫ y in D.sourceBall i x r, G (D.coordinates i y) ∂μ) atTop
      (𝓝 ((volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ * ∫ z in ball x r, G z)) := by
  let U := fun z => max (G z) 0
  let V := fun z => max (-G z) 0
  have hu : Continuous U := hG.max continuous_const
  have hv : Continuous V := hG.neg.max continuous_const
  have he (z) : U z - V z = G z := by
    unfold U V
    rcases le_total (G z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have int (F : EuclideanSpace ℝ (Fin k) → ℝ) (hF : Continuous F) : IntegrableOn F (ball x r) volume :=
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hlim := (D.positive_integral hf hw x hr hu (fun _ => le_max_right ..)).sub
    (D.positive_integral hf hw x hr hv (fun _ => le_max_right ..))
  rw [← mul_sub, ← integral_sub (int U hu) (int V hv)] at hlim
  simp only [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [D.coord_integrable hf x hr hu, D.coord_integrable hf x hr hv] with i hi hj
  rw [← mul_sub, ← integral_sub hi hj]
  simp only [he]

private theorem real_average (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : D.WeakVolume μ D.coordinates)
    (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) :
    Tendsto (fun i => ⨍ y in D.sourceBall i x r, G (D.coordinates i y) ∂μ)
      atTop (𝓝 (⨍ z in ball x r, G z)) := by
  have hm := D.positive_integral hf hw x hr (G := fun _ => 1) continuous_const
    (fun _ => zero_le_one)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hm
  have hpos (z : EuclideanSpace ℝ (Fin k)) {t : ℝ} (ht : 0 < t) : 0 < volume.real (ball z t) :=
    ENNReal.toReal_pos (measure_ball_pos volume z ht).ne' measure_ball_ne_top
  have h₀ := inv_pos.mpr (hpos 0 zero_lt_one)
  have h₁ := mul_pos h₀ (hpos x hr)
  have hlim := (D.real_integral hf hw x hr hG).div hm h₁.ne'
  rw [mul_div_mul_left _ _ h₀.ne'] at hlim
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
  refine hlim.congr' ?_
  filter_upwards [hm.eventually (lt_mem_nhds h₁)] with i hi
  rw [Pi.div_apply, setAverage_eq, smul_eq_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul hi.ne'),
    div_eq_inv_mul]

private theorem re_add_im_average {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {s : Set Y} {f : Y → ℂ} (hi : IntegrableOn f s ν) :
    ((⨍ y in s, (f y).re ∂ν : ℝ) : ℂ) + ((⨍ y in s, (f y).im ∂ν : ℝ) : ℂ) * Complex.I =
      ⨍ y in s, f y ∂ν := by
  simp only [setAverage_eq, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  rw [mul_assoc, ← mul_add]
  exact congrArg (fun c : ℂ => ((ν.real s)⁻¹ : ℝ) * c) (setIntegral_re_add_im hi)

private theorem translated_average (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) (G : EuclideanSpace ℝ (Fin k) → ℂ) :
    (⨍ t in ball (0 : EuclideanSpace ℝ (Fin k)) r, G (x - t)) = ⨍ z in ball x r, G z := by
  rw [setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center volume x r,
    ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self ((ball x r).indicator G) volume x]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp [Set.indicator, mem_ball]

/-- A single locally weak convergence statement for real compactly supported
tests gives all moving ball averages of complex continuous functions. -/
def measuredData (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : D.WeakVolume μ D.coordinates) : D.Measured μ := by
  refine ⟨D.coordinates, D.coordinates_measurable, D.coordinates_close, ?_⟩
  intro x r hr G hG
  have hre := D.real_average hf hw x hr (Complex.continuous_re.comp hG)
  have him := D.real_average hf hw x hr (Complex.continuous_im.comp hG)
  have ha := hre.ofReal.add (him.ofReal.mul_const Complex.I)
  have hi : IntegrableOn G (ball x r) volume :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  rw [translated_average, ← re_add_im_average hi]
  refine ha.congr' ?_
  filter_upwards [D.coord_integrable hf x hr hG] with i hi'
  exact re_add_im_average hi'

theorem measured_of_weakVolume (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : D.WeakVolume μ D.coordinates) : Nonempty (D.Measured μ) :=
  ⟨D.measuredData hf hw⟩

end KahlerRigidity.CheegerColding.BlowDown
