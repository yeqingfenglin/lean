import KahlerRigidity.CheegerColding.Packing
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Euclidean factors of a blow-down

The packing argument applies to a single Euclidean slice. It places no
compactness, curvature or measure assumptions on the other factor.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open MeasureTheory Metric

variable {X T : Type*} [MetricSpace X] [MetricSpace T] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} {k n : ℕ} {t : T}

/-- Every Euclidean product factor has dimension at most the real ambient dimension. -/
theorem product_dimension_le
    (D : BlowDown X (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), t)))
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r)) :
    k ≤ 2*n := by
  let e := fun z : EuclideanSpace ℝ (Fin k) => WithLp.toLp 2 (z, t)
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    rw [WithLp.prod_dist_eq_add (by norm_num)]
    change (dist x y ^ (2 : ENNReal).toReal + dist t t ^ (2 : ENNReal).toReal) ^
      (1 / (2 : ENNReal).toReal) = _
    rw [dist_self, Real.zero_rpow (by norm_num), add_zero, ← Real.rpow_mul dist_nonneg,
      mul_one_div_cancel (by norm_num), Real.rpow_one]
  exact dimension_le_of_isometry (y := 0) he D bg hf hpos

end KahlerRigidity.CheegerColding.BlowDown
