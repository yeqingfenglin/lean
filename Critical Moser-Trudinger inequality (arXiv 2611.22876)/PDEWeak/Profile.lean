import PDEWeak.Extension
import PDEWeak.BedfordTaylor
import KEBall.BedfordTaylorScaling

/-!
# The determinant equation of a shrinking mean field profile

The top Bedford–Taylor measure uses the factor n! / π^n relative to
the coordinate determinant and Euclidean volume. Converting the mass
normalization of the mean field equation removes this factor. Positive
scaling of the potential then gives the determinant on every time slice.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell CriticalMT
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

/-- Coefficient of the exponential in the coordinate determinant equation. -/
noncomputable def coefficient {n : ℕ} (Λ : ℝ) (u : ComplexModel n → ℝ) : ℝ :=
  Λ / (2^n * (n.factorial : ℝ) * CriticalMT.Weak.Z (fun x => (u x : EReal)))

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → ℝ}

theorem BoundedSolution.coefficient_pos (h : BoundedSolution Λ u) (hn : 0 < n) :
    0 < coefficient Λ u := by
  have hz := Weak.Z_pos hn (h.toWeak hn).mem
  unfold coefficient
  exact div_pos h.positive (mul_pos (by positivity) hz)

/-- The determinant of a positive multiple is homogeneous of degree n,
including solutions defined through local measures. -/
theorem BTSolution.const_mul {Ω : Opens (ComplexModel n)} {f : ComplexModel n → ℝ}
    (h : BTSolution Ω u f) {a : ℝ} (ha : 0 < a) :
    BTSolution Ω (fun x => a * u x) (fun x => a^n * f x) := by
  have hp := locallyBoundedPsh_const_mul h.equation.1 ha
  have he : topMeasure hp = determinantMeasure Ω (fun x => a^n * f x) := by
    rw [topMeasure_const_mul h.equation.1 ha, h.top_eq, determinantMeasure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    filter_upwards with z
    change ENNReal.ofReal (a^n) * ENNReal.ofReal ((n.factorial : ℝ) / Real.pi ^ n * f z) =
      ENNReal.ofReal ((n.factorial : ℝ) / Real.pi ^ n * (a^n * f z))
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n), mul_left_comm (a^n)]
  refine ⟨?_, aemeasurable_const.mul h.measurable, ?_⟩
  · filter_upwards [h.nonnegative] with z hz
    exact mul_nonneg (pow_nonneg ha.le n) hz
  · rw [← he]
    exact isLocalBedfordTaylorMeasure_top hp

/-- Any continuous representative on the open ball satisfies the
determinant equation with the original partition function. -/
theorem BoundedSolution.toBT_of_eqOn (h : BoundedSolution Λ u) (hn : 0 < n)
    {v : ComplexModel n → ℝ} (hv : ContinuousOn v (complexUnitBall n))
    (he : EqOn v u (complexUnitBall n)) :
    BTSolution (complexUnitBall n) v (fun x => coefficient Λ u * Real.exp (-v x)) := by
  have hp := (h.mem_E0.congr_of_eqOn he.symm).locallyBoundedPsh
  have hz := Weak.Z_pos hn (h.toWeak hn).mem
  have hc := (h.toWeak hn).coeff_pos hn
  have hμ : topMeasure hp = determinantMeasure (complexUnitBall n)
      (fun x => coefficient Λ u * Real.exp (-v x)) := by
    rw [topMeasure_congr hp h.equation.1 he, h.topMeasure_eq, Weak.rhs, determinantMeasure]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet] with z hz'
    rw [he hz', ← EReal.coe_neg, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le]
    apply congrArg ENNReal.ofReal
    unfold coefficient
    rw [mul_pow]
    field_simp
  refine ⟨Eventually.of_forall fun x => mul_nonneg (h.coefficient_pos hn).le
    (Real.exp_pos _).le, ?_, ?_⟩
  · exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hv.neg)).aemeasurable
      (complexUnitBall n).isOpen.measurableSet
  · rw [← hμ]
    exact isLocalBedfordTaylorMeasure_top hp

/-- The original potential itself is continuous in the ball by the
finite-energy continuity theorem, so the determinant equation applies to it. -/
theorem BoundedSolution.toBT (h : BoundedSolution Λ u) (hn : 0 < n) :
    BTSolution (complexUnitBall n) u (fun x => coefficient Λ u * Real.exp (-u x)) := by
  apply h.toBT_of_eqOn hn _ (fun _ _ => rfl)
  simpa only [EReal.toReal_coe] using (h.toWeak hn).interior hn

/-- At time t < 1 the determinant of the shrinking profile gains the
factor (1 − t)^n. Its exponential density uses the unscaled potential. -/
theorem BoundedSolution.profile (h : BoundedSolution Λ u) (hn : 0 < n)
    {v : ComplexModel n → ℝ} (hv : Continuous v) (he : EqOn v u (complexUnitBall n))
    {t : ℝ} (ht : t < 1) :
    BTSolution (complexUnitBall n) (fun x => (1-t)*v x)
      (fun x => ((1-t)^n * coefficient Λ u) * Real.exp (-v x)) := by
  simpa only [mul_assoc] using
    (h.toBT_of_eqOn hn hv.continuousOn he).const_mul (sub_pos.mpr ht)

end PDEWeak
