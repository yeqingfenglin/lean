import CriticalMT.WeakContinuity
import KEBall.CegrellDirichletComparison

/-!
# Comparing weak solutions with ordered partition functions

Ordering the two partition functions first leaves only one exponential
factor in the density comparison. Homogeneity of the Monge–Ampère
measure then divides its exponent by the complex dimension.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak

variable {n : ℕ} {Λ d : ℝ} {u v : ComplexModel n → EReal}

private theorem exp_value (hn : 0 < n) (hu : Solution Λ u)
    (x : ComplexModel n) (hx : x ∈ complexUnitBall n) :
    EReal.exp (-u x) = ENNReal.ofReal (Real.exp (-(u x).toReal)) := by
  rw [← EReal.exp_coe, EReal.coe_neg,
    (real_valued hn hu.mem (hu.coeff_pos hn) hu.equation).1 x hx]

/-- The Euclidean partition function reverses pointwise order. -/
theorem Z_antitone (hn : 0 < n) (hu : Solution Λ u) (hv : Solution Λ v)
    (h : ∀ x ∈ complexUnitBall n, (u x).toReal ≤ (v x).toReal) : Z v ≤ Z u := by
  apply ENNReal.toReal_mono (Z_lt_top hn hu.mem).ne
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with x hx
  rw [exp_value hn hu x hx, exp_value hn hv x hx]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (h x hx)))

theorem measure_ratio (hn : 0 < n) (hu : Solution Λ u) (hv : Solution Λ v)
    (hz : Z u ≤ Z v) (hd : ∀ x ∈ complexUnitBall n, (u x).toReal - (v x).toReal ≤ d) :
    domainMA hv.mem ≤ ENNReal.ofReal (Real.exp d) • domainMA hu.mem := by
  have hc : Λ / (2 * Real.pi)^n / Z v ≤ Λ / (2 * Real.pi)^n / Z u :=
    div_le_div_of_nonneg_left (div_nonneg hu.positive.le (by positivity)) (Z_pos hn hu.mem) hz
  rw [hv.equation,hu.equation,rhs,rhs,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with x hx
  rw [Pi.smul_apply,smul_eq_mul,exp_value hn hu x hx,exp_value hn hv x hx]
  have he : Real.exp (-(v x).toReal) ≤ Real.exp d * Real.exp (-(u x).toReal) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hd x hx])
  rw [mul_left_comm (ENNReal.ofReal (Real.exp d)), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (ENNReal.ofReal_le_ofReal he)

/-- The ordered comparison at a common prescribed mass. -/
theorem ratio_ordered (hn : 0 < n) (hu : Solution Λ u) (hv : Solution Λ v)
    (hz : Z u ≤ Z v) (hd : ∀ x ∈ complexUnitBall n, (u x).toReal - (v x).toReal ≤ d) :
    ∀ x ∈ complexUnitBall n, Real.exp (d / (n:ℝ)) * (u x).toReal ≤ (v x).toReal := by
  let a := Real.exp (d / (n:ℝ))
  have ha : 0 < a := Real.exp_pos _
  have hp : a ^ n = Real.exp d := by
    unfold a
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hmu : domainMA hu.mem = topMeasure (hu.mem_E0 hn).locallyBoundedPsh :=
    MA_eq_bounded hn hu.mem (hu.coeff_pos hn) hu.equation
  have hmv : domainMA hv.mem = topMeasure (hv.mem_E0 hn).locallyBoundedPsh :=
    MA_eq_bounded hn hv.mem (hv.coeff_pos hn) hv.equation
  apply IsE0.le_of_topMeasure_le_unitBall hn ((hu.mem_E0 hn).const_mul ha) (hv.mem_E0 hn)
  rw [show topMeasure ((hu.mem_E0 hn).const_mul ha).locallyBoundedPsh =
      ENNReal.ofReal (a ^ n) • topMeasure (hu.mem_E0 hn).locallyBoundedPsh from
        topMeasure_const_mul (hu.mem_E0 hn).locallyBoundedPsh ha,
    hp,← hmu,← hmv]
  exact measure_ratio hn hu hv hz hd

end CriticalMT.Weak
