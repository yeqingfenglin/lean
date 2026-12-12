import CriticalMT.Normalization
import KEBall.SphereMeasure

/-! # Returning to Euclidean volume in complex coordinates -/

set_option autoImplicit false

open MeasureTheory Metric Set TopologicalSpace KEBall
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

theorem euclidean_bound {n : ℕ} (hn : 0 < n) {Ω : Opens (ComplexModel n)}
    {R a C : ℝ} (hR : 0 < R) {u : ComplexModel n → ℝ}
    (h : domainIntegral Ω a u ≤ ENNReal.ofReal (R^(2*n)) * ENNReal.ofReal C) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (a * |u z| ^ (((n:ℝ)+1)/n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) * ENNReal.ofReal C := by
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  let f (z : ComplexModel n) := ENNReal.ofReal (Real.exp (a * |u z| ^ (((n:ℝ)+1)/n)))
  have hmap := ((complexCoordinates_measurePreserving n).restrict_preimage
    Ω.isOpen.measurableSet).lintegral_comp_emb
      (complexCoordinates n).toMeasurableEquiv.measurableEmbedding f
  have hvol : volume (ball (0 : ComplexModel n) R) =
      ENNReal.ofReal (R ^ (2*n)) * volume (unitBall n) := by
    rw [InnerProductSpace.volume_ball_of_dim_even hd, hd, ENNReal.ofReal_pow hR.le,
      volume_unitBall n hn]
  have heq : volume (unitBall n) * domainIntegral Ω a u =
      ∫⁻ z in (Ω : Set (ComplexModel n)), f z ∂volume := by
    unfold domainIntegral volume0
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      volume_unitBall n hn, ← ENNReal.ofReal_mul (by positivity),
      show Real.pi ^ n / (n.factorial : ℝ) * ((n.factorial : ℝ) / Real.pi ^ n) = 1 by field_simp,
      ENNReal.ofReal_one, one_mul]
    exact hmap
  change (∫⁻ z in (Ω : Set (ComplexModel n)), f z ∂volume) ≤ _
  rw [← heq, hvol, mul_comm (ENNReal.ofReal (R^(2*n))), mul_assoc]
  exact mul_le_mul_of_nonneg_left h bot_le

end CriticalMT
