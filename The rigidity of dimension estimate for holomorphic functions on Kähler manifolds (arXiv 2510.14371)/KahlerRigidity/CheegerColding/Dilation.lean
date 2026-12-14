import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Radial contraction of a weighted Euclidean measure

The density is needed only on the original domain. Monotonicity under a
single dilation and the Haar scaling formula give the measure bound.
-/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace KahlerRigidity.CheegerColding

/-- The image of the weighted measure under dilation by `a`, multiplied by
its Euclidean Jacobian, is bounded by the original weighted measure. -/
theorem exponentialVolume_dilation_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {J : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {a : ℝ} (hU : MeasurableSet U)
    (hJ : AEMeasurable J (volume.restrict U)) (ha : 0 < a)
    (h : ∀ x ∈ U, a • x ∈ U ∧ J x ≤ J (a • x)) :
    ENNReal.ofReal (a^n) • Measure.map (fun v => a • v) ((volume.restrict U).withDensity J)
      ≤ (volume.restrict U).withDensity J := by
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => a • v
  have hd : Measurable d := measurable_const_smul a
  have hpow := pow_pos ha n
  have hscale : Measure.map d volume = ENNReal.ofReal (a^n)⁻¹ • volume := by
    rw [show d = (a • ·) from rfl, Measure.map_addHaar_smul _ ha.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hpow)]
  refine Measure.le_iff.mpr fun s hs => ?_
  have himage : Measure.map d (volume.restrict (d ⁻¹' (s ∩ U))) =
      ENNReal.ofReal (a^n)⁻¹ • volume.restrict (s ∩ U) := by
    rw [← Measure.restrict_map hd (hs.inter hU), hscale, Measure.restrict_smul]
  have hJ' : AEMeasurable J (Measure.map d (volume.restrict (d ⁻¹' (s ∩ U)))) := by
    rw [himage, ← Measure.restrict_restrict hs]
    exact hJ.restrict.mono_ac Measure.smul_absolutelyContinuous
  have hsub : d ⁻¹' s ∩ U ⊆ d ⁻¹' (s ∩ U) := fun x hx => ⟨hx.1, (h x hx.2).1⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hd hs,
    withDensity_apply _ (hd hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hd hs), Measure.restrict_restrict hs]
  calc
    _ ≤ ENNReal.ofReal (a^n) * (∫⁻ x in d ⁻¹' (s ∩ U), J (d x)) := by
      apply mul_le_mul_right
      exact (setLIntegral_mono' ((hd hs).inter hU) (fun x hx => (h x hx.2).2)).trans
        (lintegral_mono_set hsub)
    _ = _ := by
      rw [← lintegral_map' hJ' hd.aemeasurable, himage, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hpow.le, mul_inv_cancel₀ hpow.ne',
        ENNReal.ofReal_one, one_mul]

end KahlerRigidity.CheegerColding
