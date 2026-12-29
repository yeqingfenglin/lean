import CheegerColding.ChartDensity
import PoincareLib.Geometry.Riemannian.Measure.HausdorffDensity.MeasureComparison

/-!
# Sharp comparisons with normalized Hausdorff measure on a chart

Normalization is fixed by Euclidean volume. Two successive image
bounds, one for each direction of the coordinate map, account for
the two factors of the nth power of the distortion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {n : ℕ} {D : ℝ} {S : Set X}

theorem normalized_hausdorff_ac (n : ℕ) :
    (μHE[n] : Measure X) ≪ μH[(n:ℝ)] ∧ (μH[(n:ℝ)] : Measure X) ≪ μHE[n] := by
  rw [Measure.euclideanHausdorffMeasure_def,← Measure.coe_nnreal_smul]
  exact ⟨Measure.smul_absolutelyContinuous,Measure.absolutelyContinuous_smul
    (ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n))⟩

theorem euclidean_unit_density (n : ℕ) :
    HasUnitDensity n (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  apply ae_of_all
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [Measure.addHaar_real_closedBall volume x hr'.le,finrank_euclideanSpace,Fintype.card_fin,
    mul_comm]
  exact (div_self (mul_pos (euclideanUnitBallVolume_pos n) (pow_pos hr' n)).ne').symm

theorem BiLipOn.normalized_image_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (h : BiLipOn D S f) (hD : 0 < D) (n : ℕ) :
    μHE[n] (f '' S) ≤ ENNReal.ofReal (D^n) * μHE[n] S := by
  rw [ENNReal.ofReal_pow hD.le]
  exact Poincare.HausdorffDensity.euclideanHausdorffMeasure_image_le (h.lipschitz hD.le) n

variable [ProperSpace X] [μ.Regular] [IsUnifLocDoublingMeasure μ] [μ.IsOpenPosMeasure]

theorem HasEuclideanChart.hausdorff_bounds (h : HasEuclideanChart n D S) (hD : 0 < D)
    (hμ : μ ≪ μH[(n:ℝ)]) (hμ' : (μH[(n:ℝ)] : Measure X) ≪ μ)
    (hu : HasUnitDensity n μ) :
    μ S ≤ ENNReal.ofReal (D^(2*n)) * μHE[n] S ∧
    μHE[n] S ≤ ENNReal.ofReal (D^(2*n)) * μ S := by
  obtain ⟨f,hf⟩ := h
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  let _ : Nonempty X := ⟨hs.choose⟩
  obtain ⟨g,hg,hg'⟩ := hf.inverse
  have he := normalized_hausdorff_ac (X := EuclideanSpace ℝ (Fin n)) n
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at he
  have hv := euclidean_unit_density n
  have h₁ := hf.image_volume_le hD hμ hμ' he.1 he.2 hu hv
  have h₂ := hg'.image_volume_le hD he.1 he.2 hμ hμ' hv hu
  have h₃ := hf.normalized_image_le hD n
  have h₄ := hg'.normalized_image_le hD n
  rw [hg.image_image] at h₂ h₄
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h₃ h₄
  rw [two_mul,pow_add,ENNReal.ofReal_mul (pow_pos hD n).le,mul_assoc,mul_assoc]
  exact ⟨h₂.trans (mul_le_mul_right h₃ _),h₄.trans (mul_le_mul_right h₁ _)⟩

end CheegerColding
