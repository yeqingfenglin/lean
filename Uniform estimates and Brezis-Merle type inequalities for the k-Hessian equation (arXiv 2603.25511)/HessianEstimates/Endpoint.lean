import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The strong endpoint in Theorem 1.1(1) of arXiv:2603.25511v2

We test the endpoint `n = 4`, `k = 1`, `p = 2` on the fixed Euclidean unit ball.
Every member of the family below is smooth up to and across the boundary.
The operator used here is Mathlib's real Laplacian, the first Hessian operator.
-/

noncomputable section
namespace HessianEstimates.Endpoint
open MeasureTheory InnerProductSpace Set Metric Laplacian
open scoped RealInnerProductSpace ContDiff

abbrev E := EuclideanSpace ℝ (Fin 4)
def B := ball (0 : E) 1

/-- Smooth regularizations of the signed Green kernel, adjusted at the boundary. -/
def potential (a : ℝ) (x : E) : ℝ := (a + 1)⁻¹ - (a + ‖x‖ ^ 2)⁻¹

variable {a : ℝ}

theorem smooth (ha : 0 < a) : ContDiff ℝ ∞ (potential a) := by
  exact contDiff_const.sub ((contDiff_const.add (contDiff_id.norm_sq ℝ)).inv
    fun x => ne_of_gt (add_pos_of_pos_of_nonneg ha (sq_nonneg ‖x‖)))

theorem boundary (a : ℝ) {x : E} (hx : x ∈ frontier B) : potential a x = 0 := by
  have hn : ‖x‖ = 1 := by simpa [B, frontier_ball, mem_sphere] using hx
  simp [potential, hn]

private theorem deriv_potential (ha : 0 < a) :
    fderiv ℝ (potential a) = fun x ↦ ((a + ‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x) := by
  funext x
  have h := ((hasDerivAt_inv (show a + ‖x‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add a)).const_sub ((a + 1)⁻¹)
  unfold potential
  simpa only [Function.comp_def, neg_smul, neg_neg] using h.fderiv

private theorem diag (ha : 0 < a) (x v : E) (hv : ‖v‖ = 1) :
    iteratedFDeriv ℝ 2 (potential a) x ![v, v] =
      2 / (a + ‖x‖ ^ 2) ^ 2 - 8 / (a + ‖x‖ ^ 2) ^ 3 * ⟪x, v⟫ ^ 2 := by
  rw [iteratedFDeriv_two_apply, deriv_potential ha]
  have h := (hasDerivAt_inv (show (a + ‖x‖ ^ 2) ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt x
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add a).pow 2)
  have g := h.smul ((2 • (innerSL ℝ (E := E))).hasFDerivAt (x := x))
  rw [show fderiv ℝ (fun y : E ↦ ((a + ‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) x = _
    from g.fderiv]
  simp [innerSL_apply_apply, two_smul]
  simp only [show ∀ y : E, (innerSL ℝ y) v = ⟪y, v⟫ from fun _ => rfl, real_inner_self_eq_norm_sq, hv]
  field_simp
  ring

/-- The full pointwise first Hessian density. -/
theorem laplacian_potential (ha : 0 < a) (x : E) :
    Δ (potential a) x = 8 * a / (a + ‖x‖ ^ 2) ^ 3 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [fun i => diag ha x (b i) (b.norm_eq_one i)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Polar integration on this particular ball. -/
theorem radial (f : ℝ → ℝ) :
    (∫ x in B, f ‖x‖) = 4 * volume.real B * ∫ r in (0 : ℝ)..1, r ^ 3 * f r := by
  have he : B.indicator (fun x => f ‖x‖) = fun x : E => (Iio (1 : ℝ)).indicator f ‖x‖ := by
    ext x
    simp [B, Set.indicator, mem_ball]
  rw [← integral_indicator (show MeasurableSet B from measurableSet_ball), he,
    integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  have hi : (fun r : ℝ => r ^ (4 - 1 : ℕ) • (Iio (1 : ℝ)).indicator f r) =
      (Iio (1 : ℝ)).indicator (fun r => r ^ 3 * f r) := by
    ext r
    by_cases hr : r < 1 <;> simp [hr]
  rw [hi, setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  change (4 : ℕ) • (volume.real B • _) = _
  simp [mul_assoc]
  exact Or.inl rfl

theorem ball_pos : 0 < volume.real B :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private theorem mass_integral (ha : 0 < a) :
    (∫ r in (0 : ℝ)..1, r ^ 3 * (8 * a / (a + r ^ 2) ^ 3)) = 2 / (a + 1) ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => 2 * r ^ 4 / (a + r ^ 2) ^ 2)]
  · norm_num
  · intro r _
    have h := (((hasDerivAt_id' r).pow 4).const_mul (2 : ℝ)).div
      ((((hasDerivAt_id' r).pow 2).const_add a).pow 2) (by dsimp; positivity)
    convert! h using 1
    norm_num
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intros; positivity)

/-- The total mass is uniformly bounded, even with the exact normalization. -/
theorem mass (ha : 0 < a) :
    (∫ x in B, Δ (potential a) x) = 8 * volume.real B / (a + 1) ^ 2 := by
  simp_rw [laplacian_potential ha]
  rw [radial (fun r => 8 * a / (a + r ^ 2) ^ 3), mass_integral ha]
  ring

private theorem comparison_integral (ha : 0 < a) :
    (∫ r in (0 : ℝ)..1, r ^ 3 * (1 / (2 * (a + r ^ 2) ^ 2) - 1)) =
      (Real.log (a + 1) + a / (a + 1) - Real.log a - 2) / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => (Real.log (a + r ^ 2) + a / (a + r ^ 2) - r ^ 4) / 4)]
  · norm_num [div_self ha.ne']
    ring
  · intro r _
    have h := ((hasDerivAt_id' r).pow 2).const_add a
    have hd := (((h.log (by dsimp; positivity)).add
      ((hasDerivAt_const r a).div h (by dsimp; positivity))).sub ((hasDerivAt_id' r).pow 4)).div_const 4
    convert! hd using 1
    norm_num
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intros; positivity)

theorem square_lower (ha : 0 < a) :
    volume.real B * (-Real.log a - 2) ≤ ∫ x in B, potential a x ^ 2 := by
  unfold potential
  rw [radial (fun r => ((a + 1)⁻¹ - (a + r ^ 2)⁻¹) ^ 2)]
  have hc : 0 < a + 1 := by linarith
  calc
    _ ≤ 4 * volume.real B *
        ((Real.log (a + 1) + a / (a + 1) - Real.log a - 2) / 4) := by
      nlinarith [mul_nonneg ball_pos.le (add_nonneg
        (Real.log_nonneg (show 1 ≤ a + 1 by linarith)) (div_nonneg ha.le hc.le))]
    _ ≤ _ := by
      rw [← comparison_integral ha]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on zero_le_one
      · apply Continuous.intervalIntegrable
        fun_prop (disch := intros; positivity)
      · apply Continuous.intervalIntegrable
        fun_prop (disch := intros; positivity)
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1 3)
      have hbound : (a + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [show 1 / (2 * (a + r ^ 2) ^ 2) = ((a + r ^ 2)⁻¹) ^ 2 / 2 by
        field_simp]
      nlinarith [sq_nonneg ((a + r ^ 2)⁻¹ - 2 * (a + 1)⁻¹),
        sq_le_sq₀ (by positivity) zero_le_one |>.mpr hbound]

/-- The strong `L²` estimate from the closed upper endpoint of Theorem 1.1(1)
fails even on smooth subharmonic functions with zero boundary values.
Here `Real.sqrt (∫ x in B, u x ^ 2)` is the ordinary Lebesgue `L²` norm. -/
theorem no_strong_endpoint :
    ¬ ∃ C : ℝ, ∀ u : E → ℝ, ContDiff ℝ ∞ u → (∀ x ∈ frontier B, u x = 0) →
      (∀ x ∈ B, 0 ≤ Δ u x) →
      Real.sqrt (∫ x in B, u x ^ 2) ≤ C * ∫ x in B, Δ u x := by
  rintro ⟨C, hC⟩
  let a := Real.exp (-(64 * C ^ 2 * volume.real B + 3))
  have ha : 0 < a := Real.exp_pos _
  have hV := ball_pos
  have low : (|C| * (8 * volume.real B)) ^ 2 < ∫ x in B, potential a x ^ 2 := by
    apply lt_of_lt_of_le _ (square_lower ha)
    rw [show Real.log a = _ from Real.log_exp _, mul_pow, sq_abs]
    nlinarith
  have hm := hC (potential a) (smooth ha) (fun _ h => boundary a h) (by
    intro x _
    rw [laplacian_potential ha]
    positivity)
  rw [mass ha] at hm
  have hsup : 8 * volume.real B / (a + 1) ^ 2 ≤ 8 * volume.real B :=
    div_le_self (by positivity) (one_le_pow₀ (by linarith))
  have hle := hm.trans (mul_le_mul (le_abs_self C) hsup (by positivity) (abs_nonneg C))
  exact (Real.sqrt_le_iff.mp hle).2.not_gt low

end HessianEstimates.Endpoint

