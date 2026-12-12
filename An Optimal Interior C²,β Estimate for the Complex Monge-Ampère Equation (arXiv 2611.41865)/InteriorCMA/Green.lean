import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import InteriorCMA.Contact

/-!
# The Green averaging operator

The averages use the fixed unit ball with Lebesgue measure and the
parametrization y ↦ x + s y. This gives a formula even for s=0.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set
namespace InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def ballMean (u : E → ℝ) (s : ℝ) (x : E) : ℝ :=
  ⨍ y in closedBall (0 : E) 1, u (x + s • y)

/-- The average in (2.1). -/
def green (u : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (2 / t^2) * ∫ s in (0:ℝ)..t, s * ballMean u s x

theorem continuous_ballMean {u : E → ℝ} (hu : Continuous u) :
    Continuous (fun p : ℝ × E => ballMean u p.1 p.2) := by
  let F (p : ℝ × E) (y : E) := u (p.2 + p.1 • y)
  have hf : Continuous F.uncurry := by unfold F Function.uncurry; fun_prop
  simp only [ballMean, setAverage_eq, smul_eq_mul]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous (μ := volume)
    hf (isCompact_closedBall (0 : E) 1))

theorem radial_integrable {u : E → ℝ} (hu : Continuous u) (x : E) (t : ℝ) :
    IntervalIntegrable (fun s => s * ballMean u s x) volume 0 t :=
  (continuous_id.mul ((continuous_ballMean hu).comp
    (continuous_id.prodMk continuous_const))).intervalIntegrable _ _

theorem continuous_green {u : E → ℝ} (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (green u t) := by
  let F (x : E) (s : ℝ) := s * ballMean u s x
  have hF : Continuous F.uncurry :=
    continuous_snd.mul ((continuous_ballMean hu).comp (continuous_snd.prodMk continuous_fst))
  unfold green
  simp_rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous (μ := volume)
    hF isCompact_Icc)

variable {u : E → ℝ} {x : E} {t : ℝ}

theorem green_lower (ht : 0 < t)
    (hi : IntervalIntegrable (fun s => s * ballMean u s x) volume 0 t)
    {b : ℝ} (hb : ∀ s ∈ Ioo (0:ℝ) t, b ≤ ballMean u s x) :
    b ≤ green u t x := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    (show IntervalIntegrable (fun s => s*b) volume 0 t from
      (continuous_id.mul continuous_const).intervalIntegrable _ _) hi
    (fun s hs => mul_le_mul_of_nonneg_left (hb s hs) hs.1.le)
  unfold green
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / t^2))
  rw [intervalIntegral.integral_mul_const, integral_id]
  exact le_of_eq (by field_simp; ring)

theorem green_upper (ht : 0 < t)
    (hi : IntervalIntegrable (fun s => s * ballMean u s x) volume 0 t)
    {b : ℝ} (hb : ∀ s ∈ Ioo (0:ℝ) t, ballMean u s x ≤ b) :
    green u t x ≤ b := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hi
    (show IntervalIntegrable (fun s => s*b) volume 0 t from
      (continuous_id.mul continuous_const).intervalIntegrable _ _)
    (fun s hs => mul_le_mul_of_nonneg_left (hb s hs) hs.1.le)
  unfold green
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / t^2)).trans
  rw [intervalIntegral.integral_mul_const, integral_id]
  exact le_of_eq (by field_simp; ring)

/-- The second inequality in (2.7) follows from the first with the
sharp factor 1/2. No continuity of the density is used here. -/
theorem green_quadratic_lower (ht : 0 < t)
    (hi : IntervalIntegrable (fun s => s * ballMean u s x) volume 0 t)
    {L : ℝ} (hb : ∀ s ∈ Ioo (0:ℝ) t, u x - L*s^2 ≤ ballMean u s x) :
    u x - L*t^2/2 ≤ green u t x := by
  have hi₁ : IntervalIntegrable (fun s => s*u x) volume 0 t :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s => s^3 * L) volume 0 t :=
    ((continuous_id.pow 3).mul continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hi₁.sub hi₂) hi
    (fun s hs => by
      linarith [mul_le_mul_of_nonneg_left (hb s hs) hs.1.le])
  unfold green
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / t^2))
  rw [intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_id]
  norm_num
  field_simp
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifted_mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) t) {y : E}
    (hy : y ∈ closedBall (0:E) 1) : x + s • y ∈ closedBall x t := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs.1]
  exact (mul_le_of_le_one_right hs.1.le (by simpa using hy : ‖y‖ ≤ 1)).trans hs.2.le

/-- The density estimate underlying Section 3. -/
theorem green_holder_lower (hu : Continuous u) (ht : 0 < t)
    {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β)
    (hh : ∀ y ∈ closedBall x t, u x - u y ≤ K * dist y x ^ β) :
    u x - K*t^β ≤ green u t x := by
  apply green_lower ht (radial_integrable hu x t)
  intro s hs
  have hint : IntegrableOn (fun y => u (x + s • y)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (by fun_prop)
  obtain ⟨y,hy,hav⟩ := exists_le_setAverage
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hint
  have hmem := shifted_mem (x := x) hs hy
  refine le_trans ?_ hav
  linarith [hh _ hmem, mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hmem) hβ) hK]

/-- The affine part integrates to zero on the fixed ball. -/
theorem ball_linear_zero (s : ℝ) (D : E →L[ℝ] ℝ) :
    (∫ y in closedBall (0:E) 1, D (s • y)) = 0 := by
  have hneg : MeasurePreserving Neg.neg (volume : Measure E) volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  have h := hneg.setIntegral_preimage_emb
    (MeasurableEquiv.neg E).measurableEmbedding (fun y => D (s • y)) (closedBall (0:E) 1)
  have he : Neg.neg ⁻¹' closedBall (0:E) 1 = closedBall (0:E) 1 := by
    ext y
    simp [mem_closedBall, dist_zero_right]
  rw [he] at h
  simp only [smul_neg, map_neg, integral_neg] at h
  linarith

/-- The C¹,α Taylor remainder gives the rough bound in (2.2) using only
a first derivative on the closed ball. -/
theorem green_taylor_upper (hu : Continuous u) (ht : 0 < t)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hd : ∀ y ∈ closedBall x t, DifferentiableAt ℝ u y)
    (hh : ∀ y ∈ closedBall x t,
      ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K * dist y x ^ α) :
    error u (green u) t x ≤ K*t^(1+α) := by
  unfold error
  apply sub_le_iff_le_add'.mpr
  apply green_upper ht (radial_integrable hu x t)
  intro s hs
  let D := fderiv ℝ u x
  let F (y : E) := u (x + s • y) - D (s • y)
  have hi₁ : IntegrableOn (fun y => u (x + s • y)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hi₂ : IntegrableOn (fun y => D (s • y)) (closedBall (0:E) 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hi : IntegrableOn F (closedBall (0:E) 1) volume := hi₁.sub hi₂
  obtain ⟨y,hy,hav⟩ := exists_setAverage_le
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  have hav' : ballMean u s x ≤ F y := by
    unfold ballMean
    rw [setAverage_eq]
    unfold F at hav
    rw [setAverage_eq, integral_sub hi₁ hi₂, ball_linear_zero, sub_zero] at hav
    exact hav
  have hmem := shifted_mem (x := x) hs hy
  have hnorm (z) (hz : z ∈ closedBall x t) : ‖fderiv ℝ u z - D‖ ≤ K*t^α :=
    (hh z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hz) hα) hK)
  have hrem := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    hd hnorm (mem_closedBall_self ht.le) hmem
  have hbound := hrem.trans (mul_le_mul_of_nonneg_left (show ‖x+s • y - x‖ ≤ t by
    rw [← dist_eq_norm]; exact mem_closedBall.mp hmem) (by positivity))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hbound
  rw [Real.rpow_add ht, Real.rpow_one]
  apply hav'.trans
  unfold F
  linarith [(le_abs_self _).trans hbound]

end InteriorCMA
