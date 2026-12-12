import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.NormPow
import InteriorCMA.Interior
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The annuli in Section 4.2

We use the actual open annuli, the pointwise suprema on open balls,
and the Lebesgue integrals in (4.17)–(4.18). The weak Harnack bound
is an analytic input. Summation counts each drop of the supremum twice.

We identify the kernel with the Hessian of the power potential off
the origin, prove cancellation by reflections and polarization, and
control every truncated integral. Continuity at the evaluation point
is sufficient for the limit through arbitrary positive cutoffs. The
result for the normalized Green error is `uniform_principal_value`.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA

namespace Annuli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The annulus s/2 < ‖y‖ < s. -/
def shell (s : ℝ) : Set E := ball (0:E) s \ closedBall 0 (s/2)

/-- Singular kernel with the size and cancellation used in (4.18). -/
structure Kernel (k : E → ℝ) (B : ℝ) : Prop where
  measurable : Measurable k
  nonneg : 0 ≤ B
  size : ∀ y, y ≠ 0 → |k y| ≤ B / ‖y‖ ^ Module.finrank ℝ E
  cancel : ∀ s : ℝ, 0 < s → (∫ y in shell s, k y) = 0

/-- The pointwise supremum in (4.17). -/
noncomputable def upper (v : E → ℝ) (x : E) (s : ℝ) := sSup (v '' ball x s)

/-- Weak Harnack in the mean-value form used by the paper. -/
def WeakHarnack (v : E → ℝ) (x : E) (H : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1/8 →
    (⨍ z in ball x s, upper v x (2*s) - v z) ≤
      H * (upper v x (2*s) - upper v x (s/2) + s^2)

variable {x : E} {v k : E → ℝ} {B H M s : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem upper_bounds (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hs : 0 < s) (hs1 : s ≤ 1/4) :
    0 ≤ upper v x s ∧ upper v x s ≤ M ∧ ∀ z ∈ ball x s, v z ≤ upper v x s := by
  have hb : M ∈ upperBounds (v '' ball x s) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hv z (ball_subset_ball hs1 hz)).2
  have hi : v x ∈ v '' ball x s := mem_image_of_mem _ (mem_ball_self hs)
  exact ⟨(hv x (mem_ball_self (by norm_num))).1.trans (le_csSup ⟨M,hb⟩ hi),
    csSup_le ⟨_,hi⟩ hb, fun _ hz => le_csSup ⟨M,hb⟩ (mem_image_of_mem _ hz)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_shell (s : ℝ) : MeasurableSet (shell s : Set E) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem Kernel.shell_bound (hk : Kernel k B) (hs : 0 < s)
    {y : E} (hy : y ∈ shell s) :
    |k y| ≤ B/(s/2)^Module.finrank ℝ E := by
  have hy' : s/2 < ‖y‖ := by
    simpa [mem_closedBall, dist_zero_right] using hy.2
  exact (hk.size y (norm_pos_iff.mp ((half_pos hs).trans hy'))).trans
    (div_le_div_of_nonneg_left hk.nonneg (by positivity)
      (pow_le_pow_left₀ (half_pos hs).le hy'.le _))

theorem reflected_integral (x : E) (s : ℝ) (f : E → ℝ) :
    (∫ y in ball (0:E) s, f (x-y)) = ∫ z in ball x s, f z := by
  have hn : MeasurePreserving Neg.neg (volume : Measure E) volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  have hp : MeasurePreserving (fun y => x-y) (volume : Measure E) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp hn
  have hp' := hp.setIntegral_preimage_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding f (ball x s)
  have he : (fun y => x-y) ⁻¹' ball x s = ball (0:E) s := by
    ext y
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [he] at hp'
  exact hp'

theorem volume_scaling (x : E) (hs : 0 < s) :
    volume.real (ball x s) =
      s ^ Module.finrank ℝ E * volume.real (ball (0:E) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- The annular cancellation step before applying Harnack. -/
theorem cancel_to_ball (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hs : 0 < s) (hs1 : s ≤ 1/8) :
    |∫ y in shell s, k y * v (x-y)| ≤
      B/(s/2)^Module.finrank ℝ E * ∫ z in ball x s, upper v x (2*s) - v z := by
  let U := upper v x (2*s)
  let A := B/(s/2)^Module.finrank ℝ E
  have hA : 0 ≤ A := div_nonneg hk.nonneg (by positivity)
  obtain ⟨_,hUM,hmajor⟩ := upper_bounds hv (by positivity : 0 < 2*s) (by linarith)
  have href (y : E) (hy : y ∈ ball (0:E) s) : x-y ∈ ball x s := by
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hy
  have hbounds (y : E) (hy : y ∈ ball (0:E) s) : 0 ≤ v (x-y) ∧ v (x-y) ≤ U :=
    ⟨(hv _ (ball_subset_ball (by linarith : s ≤ 1/4) (href y hy))).1,
      hmajor _ (ball_subset_ball (by linarith : s ≤ 2*s) (href y hy))⟩
  have hfin : volume (shell s : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
  have hkv : IntegrableOn (fun y => k y * v (x-y)) (shell s) volume := by
    apply IntegrableOn.of_bound hfin
      (hk.measurable.mul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (A*M)
    filter_upwards [ae_restrict_mem (measurable_shell s)] with y hy
    have hy' := hbounds y hy.1
    change ‖k y * v (x-y)‖ ≤ A*M
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy'.1]
    exact mul_le_mul (hk.shell_bound hs hy) (hy'.2.trans hUM) hy'.1 hA
  have hki : IntegrableOn k (shell s) volume := by
    apply IntegrableOn.of_bound hfin hk.measurable.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem (measurable_shell s)] with y hy
    exact (Real.norm_eq_abs _).le.trans (hk.shell_bound hs hy)
  have hgap : IntegrableOn (fun y => U-v (x-y)) (ball (0:E) s) volume := by
    apply IntegrableOn.of_bound measure_ball_lt_top
      (measurable_const.sub (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    obtain ⟨hy0,hyU⟩ := hbounds y hy
    change ‖U-v (x-y)‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyU)]
    exact (sub_le_self _ hy0).trans hUM
  have hsub : (shell s : Set E) ⊆ ball 0 s := sdiff_subset
  have hpos : 0 ≤ᵐ[volume.restrict (ball (0:E) s)] (fun y => U-v (x-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact sub_nonneg.mpr (hbounds y hy).2
  have hi₂ : IntegrableOn (fun y => k y * U) (shell s) volume := hki.mul_const U
  have hi : IntegrableOn (fun y => k y * v (x-y) - k y * U) (shell s) volume :=
    hkv.sub hi₂
  have he : (∫ y in shell s, k y * v (x-y) - k y * U) =
      ∫ y in shell s, k y * v (x-y) := by
    rw [integral_sub hkv hi₂, integral_mul_const, hk.cancel s hs, zero_mul, sub_zero]
  rw [← he, ← reflected_integral x s (fun z => upper v x (2*s) - v z)]
  apply abs_integral_le_integral_abs.trans
  have h1 : (∫ y in shell s, |k y * v (x-y) - k y * U|) ≤
      ∫ y in shell s, A*(U-v (x-y)) := by
    apply setIntegral_mono_on hi.abs ((hgap.mono_set hsub).const_mul A) (measurable_shell _)
    intro y hy
    have hyU := (hbounds y hy.1).2
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyU)]
    exact mul_le_mul_of_nonneg_right (hk.shell_bound hs hy) (sub_nonneg.mpr hyU)
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hgap hpos
    (Eventually.of_forall hsub)) hA)

/-- The scale-independent factor for (4.18), including ball volume. -/
noncomputable def factor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (B H : ℝ) : ℝ :=
  B * 2^Module.finrank ℝ E * volume.real (ball (0:E) 1) * H

/-- Equation (4.18) from the actual Harnack average in (4.17). -/
theorem annular_estimate (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hh : WeakHarnack v x H)
    (hs : 0 < s) (hs1 : s ≤ 1/8) :
    |∫ y in shell s, k y * v (x-y)| ≤ factor E B H *
      (upper v x (2*s) - upper v x (s/2) + s^2) := by
  apply (cancel_to_ball hk hmeas hv hs hs1).trans
  have h := mul_le_mul_of_nonneg_left (hh s hs hs1)
    (show 0 ≤ volume.real (ball x s) from measureReal_nonneg)
  rw [← smul_eq_mul, measure_smul_setAverage _ measure_ball_lt_top.ne, volume_scaling x hs] at h
  apply (mul_le_mul_of_nonneg_left h (div_nonneg hk.nonneg
    (by positivity : 0 ≤ (s/2)^Module.finrank ℝ E))).trans
  unfold factor
  rw [div_pow]
  exact le_of_eq (by field_simp)

noncomputable def scale (j : ℕ) := (1/2:ℝ)^j / 8

theorem scale_bounds (j : ℕ) : 0 < scale j ∧ scale j ≤ 1/8 := by
  unfold scale
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)⟩

theorem scale_succ (j : ℕ) : scale (j+1) = scale j/2 := by
  unfold scale
  rw [pow_succ]
  ring

/-- A single potential telescopes both the two-step supremum drops and
the squared source radii. This also handles the empty finite sum. -/
theorem telescoping {P F : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ j, 0 ≤ P j ∧ P j ≤ M)
    (h : ∀ j, |F j| ≤ C*(P j-P (j+2)+(scale j)^2)) (N : ℕ) :
    ∑ j ∈ Finset.range N, |F j| ≤ C*(2*M+1/48) := by
  let Q (j : ℕ) := P j + P (j+1) + 4/3 * (scale j)^2
  have htel (j) : |F j| ≤ C*(Q j - Q (j+1)) := by
    apply (h j).trans
    unfold Q
    rw [scale_succ]
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum (s := Finset.range N) (fun j _ => htel j)).trans
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  apply mul_le_mul_of_nonneg_left _ hC
  have he : scale 0 = 1/8 := by simp [scale]
  unfold Q
  rw [he]
  linarith [(hp 0).2, (hp 1).2, (hp N).1, (hp (N+1)).1, sq_nonneg (scale N)]

/-- The signed annular integral at scale 2⁻ʲ/8. -/
noncomputable def term (k v : E → ℝ) (x : E) (j : ℕ) :=
  ∫ y in shell (scale j), k y * v (x-y)

/-- Uniform control of the sum of the absolute values of the annular
integrals. The constant is independent of the truncation index. -/
theorem dyadic_absolute (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) (N : ℕ) :
    ∑ j ∈ Finset.range N, |term k v x j| ≤ factor E B H * (2*M+1/48) := by
  have hC : 0 ≤ factor E B H := by
    have hb := hk.nonneg
    unfold factor
    positivity
  let P (j : ℕ) := upper v x (2*scale j)
  have hp (j) : 0 ≤ P j ∧ P j ≤ M := by
    obtain ⟨hs,hs1⟩ := scale_bounds j
    obtain ⟨hl,hu,_⟩ := upper_bounds hv (by positivity : 0 < 2*scale j) (by linarith)
    exact ⟨hl,hu⟩
  apply telescoping hC hp
  intro j
  have he : 2*scale (j+2) = scale j/2 := by
    rw [scale_succ (j+1), scale_succ j]
    ring
  unfold P
  rw [he]
  exact annular_estimate hk hmeas hv hh (scale_bounds j).1 (scale_bounds j).2

theorem dyadic_signed (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) (N : ℕ) :
    |∑ j ∈ Finset.range N, term k v x j| ≤ factor E B H * (2*M+1/48) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (dyadic_absolute hk hmeas hv hH hh N)

theorem dyadic_summable (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) : Summable (fun j => |term k v x j|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) (dyadic_absolute hk hmeas hv hH hh)

section Truncation

/-- The cutoffs use open balls on both boundaries. -/
def band (r R : ℝ) : Set E := ball (0:E) R \ ball 0 r

/-- The genuine doubly truncated integral, with no discretization of
the radial variable. -/
noncomputable def truncated (k v : E → ℝ) (x : E) (r R : ℝ) :=
  ∫ y in band r R, k y * v (x-y)

variable {r R : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_band (r R : ℝ) : MeasurableSet (band r R : Set E) :=
  measurableSet_ball.diff measurableSet_ball

theorem band_size (hk : Kernel k B)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hr : 0 < r) (hR : R ≤ 1/4)
    (y : E) (hy : y ∈ band r R) :
    ‖k y * v (x-y)‖ ≤ B/r^Module.finrank ℝ E * M := by
  have hlow : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
  have hxin : x-y ∈ ball x R := by
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hy.1
  obtain ⟨h0,h1⟩ := hv _ (ball_subset_ball hR hxin)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul ((hk.size _ (norm_pos_iff.mp (hr.trans_le hlow))).trans
    (div_le_div_of_nonneg_left hk.nonneg (by positivity)
      (pow_le_pow_left₀ hr.le hlow _))) h1 h0 (div_nonneg hk.nonneg (by positivity))

theorem band_integrable (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hr : 0 < r) (hR : R ≤ 1/4) :
    IntegrableOn (fun y => k y * v (x-y)) (band r R) volume := by
  apply IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
    (hk.measurable.mul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (B/r^Module.finrank ℝ E * M)
  filter_upwards [ae_restrict_mem (measurable_band r R)] with y hy
  exact band_size hk hv hr hR y hy

theorem truncated_add (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R) (hR : R ≤ 1/4) :
    truncated k v x r R = truncated k v x s R + truncated k v x r s := by
  have h1 : ball (0:E) r ⊆ ball 0 s := ball_subset_ball hrs
  have h2 : ball (0:E) s ⊆ ball 0 R := ball_subset_ball hsR
  have hs : 0 < s := hr.trans_le hrs
  have he : (band r R : Set E) = band s R ∪ band r s := by unfold band; tauto_set
  have hd : Disjoint (band s R : Set E) (band r s) := by
    exact disjoint_left.mpr fun _ hy hy' => hy.2 hy'.1
  unfold truncated
  rw [he, setIntegral_union hd (measurable_band _ _)
    (band_integrable hk hmeas hv hs hR) (band_integrable hk hmeas hv hr (hsR.trans hR))]

theorem shell_ae_band (hs : 0 < s) :
    (shell s : Set E) =ᵐ[volume] band (s/2) s := by
  have hnull : ∀ᵐ y : E, y ∉ sphere (0:E) (s / 2) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure E) (0:E) (half_pos hs).ne'
  filter_upwards [hnull] with y hy
  have hne : dist y 0 ≠ s / 2 := hy
  change (y ∈ shell s) = (y ∈ band (s/2) s)
  simp only [shell, band, Set.mem_sdiff, mem_closedBall, mem_ball, le_iff_lt_or_eq,
    hne, or_false]
theorem term_eq_truncated (k v : E → ℝ) (x : E) (j : ℕ) :
    term k v x j = truncated k v x (scale (j+1)) (scale j) := by
  rw [scale_succ]
  exact setIntegral_congr_set (shell_ae_band (scale_bounds j).1)

theorem truncated_eq_sum (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (N : ℕ) :
    truncated k v x (scale N) (1/8) = ∑ j ∈ Finset.range N, term k v x j := by
  induction N with
  | zero => simp [truncated, band, scale]
  | succ j ih =>
    obtain ⟨hs,hs1⟩ := scale_bounds j
    have hle : scale (j+1) ≤ scale j := by rw [scale_succ]; linarith
    rw [Finset.sum_range_succ, truncated_add hk hmeas hv (scale_bounds (j+1)).1 hle hs1
      (by norm_num), ih, term_eq_truncated k v x j]

/-- The dyadically truncated integrals converge to the series sum. -/
theorem dyadic_limit (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) :
    Tendsto (fun N => truncated k v x (scale N) (1/8)) atTop
      (𝓝 (∑' j, term k v x j)) := by
  simp_rw [truncated_eq_sum hk hmeas hv]
  have hu : Summable (fun j => term k v x j) :=
    (dyadic_summable hk hmeas hv hH hh).of_abs
  exact hu.hasSum.tendsto_sum_nat

theorem short_band (hk : Kernel k B)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hs : 0 < s) (hs1 : s ≤ 1/4) (hr : s/2 ≤ r) :
    |truncated k v x r s| ≤ factor E B M := by
  have hsub : (band r s : Set E) ⊆ ball 0 s := sdiff_subset
  have hfin : volume (band r s : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
  have hsub' : (band r s : Set E) ⊆ band (s/2) s :=
    fun _ hy => ⟨hy.1, fun h => hy.2 (ball_subset_ball hr h)⟩
  have hM := (hv x (mem_ball_self (by norm_num))).1.trans (hv x (mem_ball_self (by norm_num))).2
  have hB := hk.nonneg
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hfin
    (fun y hy => band_size hk hv (half_pos hs) hs1 y (hsub' hy))).trans
  apply (mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_ball_lt_top.ne)
    (by positivity)).trans
  rw [volume_scaling _ hs, div_pow]
  unfold factor
  exact le_of_eq (by field_simp)

/-- Uniform in every inner radius. At most one incomplete dyadic
annulus remains, and its contribution is bounded using the kernel size. -/
theorem all_cutoffs (hk : Kernel k B) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) (hr : 0 < r) (hr1 : r ≤ 1/8) :
    |truncated k v x r (1/8)| ≤ factor E B H * (2*M+1/48) + factor E B M := by
  obtain ⟨N,hl,hu⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 8*r)
    (by linarith : 8*r ≤ 1) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hhigh : r ≤ scale N := by unfold scale; linarith
  have hlow : scale N/2 ≤ r := by rw [← scale_succ]; unfold scale; linarith
  obtain ⟨hs,hs1⟩ := scale_bounds N
  rw [truncated_add hk hmeas hv hr hhigh hs1 (by norm_num), truncated_eq_sum hk hmeas hv]
  exact (abs_add_le _ _).trans (add_le_add (dyadic_signed hk hmeas hv hH hh N)
    (short_band hk hv hs (by linarith) hlow))

end Truncation

section Newton

/-- The off-origin Newton potential Hessian kernel, with the constant
inverse surface area omitted. The two vectors are real directions. -/
noncomputable def newton (a b y : E) : ℝ :=
  (⟪a,b⟫ - (Module.finrank ℝ E : ℝ) * (⟪a,y⟫ * ⟪b,y⟫) / ‖y‖^2) / ‖y‖^Module.finrank ℝ E

omit [FiniteDimensional ℝ E] in
theorem measurable_newton (a b : E) : Measurable (newton a b) := by
  have h (v : E) : Measurable (fun y => ⟪v,y⟫) :=
    (continuous_const.inner continuous_id).measurable
  exact (measurable_const.sub ((measurable_const.mul ((h a).mul (h b))).div
    (continuous_norm.measurable.pow_const 2))).div (continuous_norm.measurable.pow_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newton_size (a b : E) {y : E} (hy : y ≠ 0) :
    |newton a b y| ≤
      ((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖ / ‖y‖^Module.finrank ℝ E := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 ≤ d := by unfold d; positivity
  have hy0 := norm_pos_iff.mpr hy
  have hmul := mul_le_mul (abs_real_inner_le_norm a y) (abs_real_inner_le_norm b y)
    (abs_nonneg _) (by positivity)
  have h : |d*(⟪a,y⟫*⟪b,y⟫)/‖y‖^2| ≤ d*‖a‖*‖b‖ := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg (sq_nonneg ‖y‖),
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hmul hd]
  unfold newton
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖y‖^Module.finrank ℝ E)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sub _ _).trans
  change |⟪a,b⟫| + |d*(⟪a,y⟫*⟪b,y⟫)/‖y‖^2| ≤ (d+1)*‖a‖*‖b‖
  linarith [abs_real_inner_le_norm a b]

variable {r : ℝ}

theorem newton_integrable (a b : E) (hr : 0 < r) (s : ℝ) :
    IntegrableOn (newton a b) (band r s) volume := by
  have hfin : volume (band r s : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
  apply IntegrableOn.of_bound hfin (measurable_newton a b).aestronglyMeasurable
    (((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖/r^Module.finrank ℝ E)
  filter_upwards [ae_restrict_mem (measurable_band r s)] with y hy
  have hy' : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
  rw [Real.norm_eq_abs]
  exact (newton_size a b (norm_pos_iff.mp (hr.trans_le hy'))).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hr.le hy' _))

/-- Reflection shows that the diagonal integrals depend only on the
length of the direction. -/
theorem newton_rotation {a b : E} (hab : ‖a‖ = ‖b‖) (r s : ℝ) :
    (∫ y in band r s, newton a a y) = ∫ y in band r s, newton b b y := by
  let T := Submodule.reflection (Submodule.span ℝ ({a-b} : Set E))ᗮ
  have hT : T a = b := Submodule.reflection_sub hab
  have hinv : T ⁻¹' band r s = band r s := by
    ext y
    simp [band, mem_ball, dist_zero_right]
  have hh := T.measurePreserving.setIntegral_preimage_emb
    T.toMeasurableEquiv.measurableEmbedding (newton b b) (band r s)
  rw [hinv] at hh
  rw [← hT] at hh ⊢
  simp only [newton, T.inner_map_map, T.norm_map] at hh ⊢
  exact hh

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newton_trace (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {y : E} (hy : y ≠ 0) : ∑ i, newton (b i) (b i) y = 0 := by
  have hpos := norm_pos_iff.mpr hy
  simp only [newton, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, ← sq]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    b.sum_sq_inner_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_div_cancel_right₀ _ (by positivity : ‖y‖^2 ≠ 0),
    sub_self, zero_div]

theorem newton_unit_cancel [Nontrivial E] {a : E} (ha : ‖a‖ = 1) (hr : 0 < r) (s : ℝ) :
    (∫ y in band r s, newton a a y) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have htrace : (∫ y in band r s, ∑ i, newton (b i) (b i) y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hy' : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
    exact newton_trace b (norm_pos_iff.mp (hr.trans_le hy'))
  rw [integral_finsetSum _ (fun i _ => newton_integrable (b i) (b i) hr s)] at htrace
  have hi (i) := newton_rotation ((b.norm_eq_one i).trans ha.symm) r s
  simp_rw [hi] at htrace
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htrace
  exact (mul_eq_zero.mp htrace).resolve_left
    (by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne')

theorem newton_diagonal_cancel [Nontrivial E] (a : E) (hr : 0 < r) (s : ℝ) :
    (∫ y in band r s, newton a a y) = 0 := by
  by_cases ha : a = 0
  · simp [ha, newton]
  let e := ‖a‖⁻¹ • a
  have hp := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have h (y : E) : newton a a y = ‖a‖^2 * newton e e y := by
    unfold newton e
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
    simp only [div_eq_mul_inv]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, newton_unit_cancel he hr s, mul_zero]

/-- Cancellation for mixed entries follows from polarization. -/
theorem newton_band_cancel [Nontrivial E] (a b : E) (hr : 0 < r) (s : ℝ) :
    (∫ y in band r s, newton a b y) = 0 := by
  have he (y : E) : newton a b y =
      (newton (a+b) (a+b) y - newton (a-b) (a-b) y) * (1/4) := by
    simp only [newton, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm a b]
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_sub (newton_integrable _ _ hr s) (newton_integrable _ _ hr s),
    newton_diagonal_cancel _ hr s, newton_diagonal_cancel _ hr s, sub_zero, zero_mul]

theorem newton_cancel [Nontrivial E] (a b : E) (hs : 0 < s) :
    (∫ y in shell s, newton a b y) = 0 := by
  rw [← newton_band_cancel a b (half_pos hs) s]
  apply setIntegral_congr_set
  exact shell_ae_band hs

theorem newton_kernel [Nontrivial E] (a b : E) :
    Kernel (newton a b) (((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖) :=
  ⟨measurable_newton a b, by positivity, fun _ => newton_size a b,
    fun _ hs => newton_cancel a b hs⟩

/-- A last fractional annulus costs at most a dimensional constant
times the local oscillation at the centre. -/
theorem newton_remainder [Nontrivial E] (a b : E) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M)
    (hs : 0 < s) (hs1 : s ≤ 1/4) (hr : s/2 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) (hosc : ∀ z ∈ ball x s, |v z - v x| ≤ δ) :
    |truncated (newton a b) v x r s| ≤
      factor E (((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖) 1 * δ := by
  let B := ((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖
  have hk := newton_kernel a b
  have hr0 := (half_pos hs).trans_le hr
  have hsub : (band r s : Set E) ⊆ ball 0 s := sdiff_subset
  have hfin : volume (band r s : Set E) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
  have he : truncated (newton a b) v x r s =
      ∫ y in band r s, newton a b y * v (x-y) - newton a b y * v x := by
    rw [integral_sub (band_integrable hk hmeas hv hr0 hs1)
      ((newton_integrable a b hr0 s).mul_const (v x)), integral_mul_const,
      newton_band_cancel a b hr0 s, zero_mul, sub_zero]
    rfl
  have hnorm (y : E) (hy : y ∈ band r s) :
      ‖newton a b y * v (x-y) - newton a b y * v x‖ ≤ B/(s/2)^Module.finrank ℝ E * δ := by
    have hlow : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
    have hx : x-y ∈ ball x s := by
      simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hy.1
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul ((hk.size _ (norm_pos_iff.mp (hr0.trans_le hlow))).trans
      (div_le_div_of_nonneg_left hk.nonneg (by positivity)
        (pow_le_pow_left₀ (half_pos hs).le (hr.trans hlow) _))) (hosc _ hx)
      (abs_nonneg _) (div_nonneg hk.nonneg (by positivity))
  rw [he, ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hfin hnorm).trans
  have hB : 0 ≤ B := hk.nonneg
  apply (mul_le_mul_of_nonneg_left (measureReal_mono hsub measure_ball_lt_top.ne)
    (by positivity)).trans
  rw [volume_scaling _ hs, div_pow]
  unfold factor B
  exact le_of_eq (by field_simp)

theorem scale_antitone : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro j
  rw [scale_succ]
  linarith [(scale_bounds j).1]

/-- Right-hand limit at zero along all positive radii, assuming
continuity at the one point where the integral is evaluated. -/
theorem principal_value [Nontrivial E] (a b : E) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) (hc : ContinuousAt v x) :
    Tendsto (fun r => truncated (newton a b) v x r (1/8)) (𝓝[>] 0)
      (𝓝 (∑' j, term (newton a b) v x j)) := by
  have hk := newton_kernel a b
  let A := factor E (((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖) 1
  have hA : 0 ≤ A := by unfold A factor; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (dyadic_limit hk hmeas hv hH hh) (ε/2) (half_pos hε))
  let δ := ε/2/(A+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,hcont⟩ := Metric.continuousAt_iff.mp hc δ hδ
  have hsmall : A*δ < ε/2 := by
    unfold δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [Ioo_mem_nhdsGT (scale_bounds N).1,
    Ioo_mem_nhdsGT (half_pos hρ)] with r hr hr'
  have hr0 : 0 < r := hr.1
  have hr1 := hr.2.le.trans (scale_bounds N).2
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 8*r)
    (by linarith : 8*r ≤ 1) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hhigh : r ≤ scale j := by unfold scale; linarith
  have hlow : scale j/2 < r := by rw [← scale_succ]; unfold scale; linarith
  have hj : N ≤ j := by
    by_contra! hlt
    have he := scale_antitone (Nat.succ_le_iff.mpr hlt)
    rw [scale_succ] at he
    exact (hr.2.trans_le he).not_ge hlow.le
  obtain ⟨hs,hs1⟩ := scale_bounds j
  have hosc (z : E) (hz : z ∈ ball x (scale j)) : |v z - v x| ≤ δ := by
    rw [← Real.dist_eq]
    exact (hcont (show dist z x < ρ by linarith [mem_ball.mp hz,hr'.2])).le
  have hrem := (newton_remainder a b hmeas hv hs (by linarith) hlow.le hδ hosc).trans_lt hsmall
  rw [truncated_add hk hmeas hv hr.1 hhigh hs1 (by norm_num)]
  apply lt_of_le_of_lt (dist_triangle _ (truncated (newton a b) v x (scale j) (1/8)) _)
  rw [Real.dist_eq, add_sub_cancel_left]
  exact (add_lt_add hrem (hN j hj)).trans_eq (add_halves ε)

end Newton

section Potential

/-- The power potential in real dimension above two, before division
by the area of the unit sphere. -/
noncomputable def potential (y : E) : ℝ :=
  (2 - (Module.finrank ℝ E : ℝ))⁻¹ * ‖y‖ ^ (2 - (Module.finrank ℝ E : ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_power_fderiv {y : E} (hy : y ≠ 0) (p : ℝ) :
    HasFDerivAt (fun z : E => ‖z‖ ^ p) ((p * ‖y‖ ^ (p - 2)) • innerSL ℝ y) y := by
  -- The off-origin computation in Mathlib's hasFDerivAt_norm_rpow works for every p.
  apply HasStrictFDerivAt.hasFDerivAt
  convert! (hasStrictFDerivAt_norm_sq y).rpow_const (p := p / 2) (by simp [hy]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem potential_fderiv (hd : 2 < Module.finrank ℝ E) {y : E} (hy : y ≠ 0) :
    fderiv ℝ potential y = (‖y‖ ^ (-(Module.finrank ℝ E : ℝ))) • innerSL ℝ y := by
  let d : ℝ := Module.finrank ℝ E
  have hd' : (2:ℝ) < d := by unfold d; exact_mod_cast hd
  have h : 2-d ≠ 0 := by linarith
  have hf := ((norm_power_fderiv hy (2-d)).const_mul (2-d)⁻¹).fderiv
  rw [smul_smul, inv_mul_cancel_left₀ h, show 2-d-2 = -d by ring] at hf
  exact hf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem potential_hessian (hd : 2 < Module.finrank ℝ E) {y : E} (hy : y ≠ 0)
    (a b : E) : fderiv ℝ (fderiv ℝ potential) y a b = newton a b y := by
  have hpos := norm_pos_iff.mpr hy
  have he : fderiv ℝ (potential (E := E)) =ᶠ[𝓝 y]
      ((fun z : E => ‖z‖ ^ (-(Module.finrank ℝ E : ℝ))) • (innerSL ℝ (E := E))) := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    exact potential_fderiv hd hz
  have hf := ((norm_power_fderiv hy (-(Module.finrank ℝ E : ℝ))).smul
    (innerSL ℝ (E := E)).hasFDerivAt).fderiv
  rw [he.fderiv_eq, hf]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    Real.rpow_sub hpos, Real.rpow_two, Real.rpow_neg hpos.le, Real.rpow_natCast,
    newton]
  let d := Module.finrank ℝ E
  change (‖y‖^d)⁻¹ * ⟪a,b⟫ + (-(d:ℝ) * ((‖y‖^d)⁻¹ / ‖y‖^2) * ⟪y,a⟫) * ⟪y,b⟫ = _
  rw [real_inner_comm y a, real_inner_comm y b]
  unfold d
  ring

theorem hessian_truncated (hd : 2 < Module.finrank ℝ E)
    (a b : E) (v : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in band r (1/8), fderiv ℝ (fderiv ℝ potential) y a b * v (x-y)) =
    truncated (newton a b) v x r (1/8) := by
  apply setIntegral_congr_fun (measurable_band _ _)
  intro y hy
  have hlow : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
  simp only [potential_hessian hd (norm_pos_iff.mp (hr.trans_le hlow))]

/-- The actual Hessian integral converges to the series sum. -/
theorem hessian_principal_value [Nontrivial E] (hd : 2 < Module.finrank ℝ E)
    (a b : E) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) (hc : ContinuousAt v x) :
    Tendsto (fun r => ∫ y in band r (1/8),
      fderiv ℝ (fderiv ℝ potential) y a b * v (x-y)) (𝓝[>] 0)
      (𝓝 (∑' j, term (newton a b) v x j)) := by
  apply (principal_value a b hmeas hv hH hh hc).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hessian_truncated hd a b v x hr).symm

/-- Directly apply the estimates to the truncated Hessian integrals. -/
theorem hessian_cutoffs [Nontrivial E] (hd : 2 < Module.finrank ℝ E)
    (a b : E) (hmeas : Measurable v)
    (hv : ∀ z ∈ ball x (1/4), 0 ≤ v z ∧ v z ≤ M) (hH : 0 ≤ H)
    (hh : WeakHarnack v x H) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/8) :
    let A := ((Module.finrank ℝ E:ℝ)+1)*‖a‖*‖b‖
    |∫ y in band r (1/8), fderiv ℝ (fderiv ℝ potential) y a b * v (x-y)| ≤
      factor E A H * (2*M+1/48) + factor E A M := by
  rw [hessian_truncated hd a b v x hr]
  exact all_cutoffs (newton_kernel a b) hmeas hv hH hh hr hr1

end Potential

/-- The normalized error used in (4.16). -/
noncomputable def normalized (u : E → ℝ) (t : ℝ) (x : E) :=
  (green u t x - u x)/t^2

/-- Applying (4.13) on the enlarged interior ball and (4.17) at the
point under consideration. This estimate is simultaneous in the
potential, centre, radius, unit directions and truncation index. -/
theorem uniform_principal_value {n : ℕ} (o : ComplexModel n) {α K m L : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      GradientBound u (ball o 2) α K → BallRootData o g (1/4) m M L →
      (∀ p ∈ ball o (3/2), GreenLaws 0 (zoom p (1/4) u) (pull p (1/4) g)) →
      ∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1,
      WeakHarnack (normalized u t) x H →
      ∀ a b : ComplexModel n, ‖a‖ = 1 → ‖b‖ = 1 →
      (∀ N : ℕ, ∑ j ∈ Finset.range N, |term (newton a b) (normalized u t) x j| ≤ C) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1/8 →
        |∫ y in band r (1/8), fderiv ℝ (fderiv ℝ potential) y a b *
          normalized u t (x-y)| ≤ C) ∧
      Tendsto (fun r => ∫ y in band r (1/8),
        fderiv ℝ (fderiv ℝ potential) y a b * normalized u t (x-y)) (𝓝[>] 0)
        (𝓝 (∑' j, term (newton a b) (normalized u t) x j)) ∧
      |∑' j, term (newton a b) (normalized u t) x j| ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := quadratic_small_scales o hn hα hα1 hK hm hL M
    (show (0:ℝ) < 1/4 by norm_num)
  let B := (Module.finrank ℝ (ComplexModel n) : ℝ)+1
  let D := factor (ComplexModel n) B H * (2*C+1/48) + factor (ComplexModel n) B C
  refine ⟨D, by unfold D factor B; positivity, ?_⟩
  intro u g hu grad root laws t ht ht1 x hx hh a b ha hb
  have hscaled : ∀ p ∈ ball o (2-2*(1/4)), GreenLaws 0 (zoom p (1/4) u) (pull p (1/4) g) :=
    by norm_num; exact laws
  have hest := h u g grad root hscaled t ht (by linarith)
  have hv (z : ComplexModel n) (hz : z ∈ ball x (1/4)) :
      0 ≤ normalized u t z ∧ normalized u t z ≤ C := by
    have hmem : z ∈ ball o (2-2*(1/4)) := by
      apply mem_ball.mpr
      linarith [dist_triangle z x o, mem_ball.mp hx, mem_ball.mp hz]
    obtain ⟨hl,hr⟩ := hest z hmem
    exact ⟨div_nonneg hl (sq_nonneg t), (div_le_iff₀ (by positivity : 0 < t^2)).mpr hr⟩
  have hk := newton_kernel a b
  rw [ha,hb,mul_one,mul_one] at hk
  have hd : 2 < Module.finrank ℝ (ComplexModel n) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
    omega
  have hc : Continuous (normalized u t) :=
    ((continuous_green hu ht.le).sub hu).div_const (t^2)
  have hmeas := hc.measurable
  have hp := hessian_principal_value hd a b hmeas hv hH hh (hc.continuousAt (x := x))
  have hbnd (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1/8) :
      |∫ y in band r (1/8), fderiv ℝ (fderiv ℝ potential) y a b *
        normalized u t (x-y)| ≤ D := by
    have h := hessian_cutoffs hd a b hmeas hv hH hh hr hr1
    simp only [ha,hb,mul_one] at h
    exact h
  refine ⟨fun N => (dyadic_absolute hk hmeas hv hH hh N).trans
    (le_add_of_nonneg_right (by unfold factor B; positivity)), hbnd, hp, ?_⟩
  apply le_of_tendsto hp.abs
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with r hr
  exact hbnd r hr.1 hr.2.le

/-- The uniform absolute bound on finite dyadic sums alone. -/
theorem uniform_newton {n : ℕ} (o : ComplexModel n) {α K m L : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      GradientBound u (ball o 2) α K → BallRootData o g (1/4) m M L →
      (∀ p ∈ ball o (3/2), GreenLaws 0 (zoom p (1/4) u) (pull p (1/4) g)) →
      ∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1,
      WeakHarnack (normalized u t) x H →
      ∀ a b : ComplexModel n, ‖a‖ = 1 → ‖b‖ = 1 → ∀ N : ℕ,
      ∑ j ∈ Finset.range N, |term (newton a b) (normalized u t) x j| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_principal_value o hn hα hα1 hK hm hL M hH
  refine ⟨C,hC,?_⟩
  intro u g hu grad root laws t ht ht1 x hx hh a b ha hb
  exact (h u g hu grad root laws t ht ht1 x hx hh a b ha hb).1

end Annuli
end InteriorCMA
