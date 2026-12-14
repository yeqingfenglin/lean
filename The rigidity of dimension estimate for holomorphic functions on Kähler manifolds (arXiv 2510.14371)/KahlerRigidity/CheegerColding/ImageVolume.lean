import KahlerRigidity.CheegerColding.IntrinsicBalls
import KahlerRigidity.CheegerColding.Volume
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A volume ratio bound from a Lipschitz image

The metric volume and the normalized Hausdorff measure on the target
use the same dimensional normalization. Covering a fixed target ball
therefore gives a bound independent of the center and the source scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Metric PoincareMT
open scoped Manifold ContDiff Bundle ENNReal NNReal

namespace KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X}

private theorem normalized_image_le {A B : Type*}
    [EMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [EMetricSpace B] [MeasurableSpace B] [BorelSpace B]
    {K : ℝ≥0} {S : Set A} {F : A → B} (hl : LipschitzOnWith K F S) (m : ℕ) :
    μHE[m] (F '' S) ≤ (K : ℝ≥0∞) ^ m * μHE[m] S := by
  have h := hl.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  rw [ENNReal.rpow_natCast] at h
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, mul_left_comm ((K : ℝ≥0∞) ^ m)]
  exact mul_le_mul_right h _

omit [PreconnectedSpace X] in
/-- Image volume inequality with the intrinsic Riemannian distance.
No measurability or injectivity of the image is needed. -/
theorem riemannian_image_volume_le {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {K : ℝ≥0} {S : Set X} {F : X → E}
    (h : ∀ y ∈ S, ∀ z ∈ S, edist (F y) (F z) ≤ (K : ℝ≥0∞) * g.edist y z) :
    μHE[m] (F '' S) ≤ (K : ℝ≥0∞) ^ m * g.volumeMeasure S := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric (𝓡 m) X
  have hl : LipschitzOnWith K F S := fun y hy z hz => h y hy z hz
  exact normalized_image_le hl m

/-- In any real normed target of the full dimension, an image containing
a ball of radius `δ` gives a uniform lower bound for the source volume ratio. -/
theorem image_volume_lower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (he : Module.finrank ℝ E = 2*n) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {R C δ : ℝ} (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : X) (r : ℝ), 0 < r → ∀ (F : X → E) (b : E),
      (∀ y ∈ ball p (r*R), ∀ z ∈ ball p (r*R), dist (F y) (F z) ≤ C/r * dist y z) →
      ball b δ ⊆ F '' (ball p (r*R)) → c ≤ volumeRatio g.volumeMeasure n p (r*R) := by
  let ν : Measure E := μHE[m]
  let : ν.IsAddHaarMeasure := by
    unfold ν
    rw [hdim, ← he]
    infer_instance
  have hm : 0 < (ν (ball (0 : E) δ)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos ν 0 hδ).ne' measure_ball_lt_top.ne
  refine ⟨(ν (ball (0 : E) δ)).toReal / (C * R)^m,
    div_pos hm (pow_pos (mul_pos hC hR) _), ?_⟩
  intro p r hr F b hl hcover
  let K : ℝ≥0 := ⟨C/r, (div_pos hC hr).le⟩
  have hk : (K : ℝ≥0∞) = ENNReal.ofReal (C/r) := ENNReal.ofReal_coe_nnreal.symm
  have hbound : ν (ball (0 : E) δ) ≤ (K : ℝ≥0∞)^m * g.volumeMeasure (ball p (r*R)) := by
    rw [← Measure.addHaar_ball_center ν b δ]
    refine (measure_mono hcover).trans (riemannian_image_volume_le ?_)
    intro y hy z hz
    rw [edist_dist, hk, ← ENNReal.ofReal_toReal (g.edist_ne_top y z),
      ← hd, ← ENNReal.ofReal_mul (div_pos hC hr).le]
    exact ENNReal.ofReal_le_ofReal (hl y hy z hz)
  have hfin := volume_ball_ne_top hc hd p (r*R) (mul_pos hr hR)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin) hbound
  rw [hk, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_pos hC hr).le] at hreal
  unfold volumeRatio
  rw [← hdim]
  refine (div_le_div_of_nonneg_right hreal (pow_pos (mul_pos hC hR) m).le).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- The sup norm on an array of `n` complex coordinates gives a target of
real dimension `2*n`. -/
theorem complex_image_volume_lower (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {R C δ : ℝ} (hR : 0 < R) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : X) (r : ℝ), 0 < r →
      ∀ (F : X → Fin n → ℂ) (b : Fin n → ℂ),
      (∀ y ∈ ball p (r*R), ∀ z ∈ ball p (r*R), dist (F y) (F z) ≤ C/r * dist y z) →
      ball b δ ⊆ F '' (ball p (r*R)) → c ≤ volumeRatio g.volumeMeasure n p (r*R) := by
  apply image_volume_lower (Fin n → ℂ) _ hdim hc hd hR hC hδ
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

end KahlerRigidity.CheegerColding
