import KahlerRigidity.CompactFactorConnection
import PoincareLib.Geometry.Riemannian.Measure.HausdorffDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Riemannian volume growth of the projective product

In the two stereographic charts the metric coefficients depend only on
the projective coordinate. On each closed unit disk the volume density
therefore has a uniform upper bound for all horizontal coordinates.
The two resulting cylinders control every product ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter Set Metric MeasureTheory
open scoped Manifold Bundle Topology ContDiff ENNReal NNReal

namespace KahlerRigidity.CompactFactor.ProjectiveLine

open ExampleMetric ExampleMetric.ProductGeometry

variable {m n : ℕ} (c : RealModel n ≃L[ℝ] (Option (Fin m) → ℂ))
  {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}

local notation "Z" => (Base m × OnePoint ℂ)

/-- Parametric cylinders for the two charts. -/
private def cylinder (p : Base m) (r : ℝ) : Set (RealModel n) :=
  splitCoordinates c ⁻¹' (closedBall (0 : ℂ) 1 ×ˢ ball p r)

private theorem measurable_cylinder (p : Base m) (r : ℝ) :
    MeasurableSet (cylinder c p r) :=
  (measurableSet_closedBall.prod measurableSet_ball).preimage
    (splitCoordinates c).continuous.measurable

private theorem cylinder_volume :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (p : Base m) (r : ℝ), 0 < r →
      volume (cylinder c p r) = A * ENNReal.ofReal (r ^ (2*m)) := by
  let μ := (volume : Measure (RealModel n)).map (splitCoordinates c)
  let ν := (volume : Measure ℂ).prod (volume : Measure (Base m))
  have hμ : μ.IsAddHaarMeasure := (splitCoordinates c).isAddHaarMeasure_map volume
  let a := Measure.addHaarScalarFactor μ ν
  have he : μ = a • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨a * volume (closedBall (0 : ℂ) 1) * volume (ball (0 : Base m) 1), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (measure_closedBall_lt_top.ne)) measure_ball_lt_top.ne
  intro p r hr
  have hd : Module.finrank ℝ (Base m) = 2*m := by
    rw [← Module.finrank_mul_finrank ℝ ℂ]
    simp [Base, Complex.finrank_real_complex]
  have h : μ (closedBall (0 : ℂ) 1 ×ˢ ball p r) = volume (cylinder c p r) :=
    Measure.map_apply (splitCoordinates c).continuous.measurable
      (measurableSet_closedBall.prod measurableSet_ball)
  rw [← h, he, Measure.smul_apply]
  change (a : ℝ≥0∞) * ν _ = _
  unfold ν
  rw [Measure.prod_prod, Measure.addHaar_ball_of_pos _ p hr, hd]
  ac_rfl

section Density

private theorem density_vertical (he : e ∈ atlas ℂ (OnePoint ℂ))
    (x y : RealModel n) (h : c x none = c y none) :
    letI := realAtlas c
    letI := realManifold c
    (globalMetric c).pullbackVolumeDensity (patch c e).symm x =
      (globalMetric c).pullbackVolumeDensity (patch c e).symm y := by
  let _ := realAtlas c
  let _ := realManifold c
  unfold RiemannianMetric.pullbackVolumeDensity
  congr 3
  funext i j
  rw [← globalMetric_chart c he, ← globalMetric_chart c he]
  change coefficients c (-1) x _ _ = coefficients c (-1) y _ _
  rw [coefficients_apply, coefficients_apply, h]

private theorem density_bound (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := realAtlas c
    letI := realManifold c
    ∃ A : ℝ, ∀ (p : Base m) (r : ℝ) (x : RealModel n), x ∈ cylinder c p r →
      (globalMetric c).pullbackVolumeDensity (patch c e).symm x ≤ A := by
  let _ := realAtlas c
  let _ := realManifold c
  let ρ := (globalMetric c).pullbackVolumeDensity (patch c e).symm
  have hρ : Continuous ρ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact ((globalMetric c).contDiffAt_pullbackVolumeDensity
      ((patch_symm_localDiffeomorph c he).contMDiff x)
      (patch_invertible c he x).injective).1.continuousAt
  let i := fun z : ℂ => (splitCoordinates c).symm (z,0)
  have hi : Continuous i := (splitCoordinates c).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨A,hA⟩ := ((isCompact_closedBall (0 : ℂ) 1).image (hρ.comp hi)).bddAbove
  refine ⟨A, ?_⟩
  intro p r x hx
  have hz : c x none ∈ closedBall (0 : ℂ) 1 := hx.1
  have heq : c x none = c (i (c x none)) none := by
    unfold i
    rw [splitCoordinates_symm]
    rfl
  rw [density_vertical c he x _ heq]
  exact hA (mem_image_of_mem _ hz)

end Density


private theorem patch_volume_bound (he : e ∈ atlas ℂ (OnePoint ℂ)) :
    letI := realAtlas c
    letI := realManifold c
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (p : Base m) (r : ℝ), 0 < r →
      (globalMetric c).volumeMeasure ((patch c e).symm '' cylinder c p r) ≤
        A * ENNReal.ofReal (r ^ (2*m)) := by
  let _ := realAtlas c
  let _ := realManifold c
  obtain ⟨A, hA, hvol⟩ := cylinder_volume c
  obtain ⟨B, hB⟩ := density_bound c he
  refine ⟨ENNReal.ofReal B * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro p r hr
  have hch : patch c e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ Z :=
    IsManifold.subset_maximalAtlas ⟨e,he,rfl⟩
  rw [(globalMetric c).volumeMeasure_image_eq_lintegral_pullbackVolumeDensity
    (patch c e).symm (patch_symm_localDiffeomorph c he).contMDiff.contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas hch) (measurable_cylinder c p r)
    (fun x _ => patch_target c he x)]
  refine le_trans (b := ∫⁻ _ in cylinder c p r, ENNReal.ofReal B) ?_ ?_
  · exact setLIntegral_mono' (measurable_cylinder c p r)
      (fun x hx => ENNReal.ofReal_le_ofReal (hB p r x hx))
  · rw [setLIntegral_const, hvol p r hr, mul_assoc]

private theorem patch_mem {p : Base m} {r : ℝ} (x : Base m) (hx : x ∈ ball p r)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
    (x,e.symm z) ∈ (patch c e).symm '' cylinder c p r := by
  refine ⟨(splitCoordinates c).symm (z,x),?_,?_⟩
  · unfold cylinder
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hz,hx⟩
  · rw [patch_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Uniform cylinder bound for the actual Riemannian volume. Only the
horizontal projection is restricted. -/
theorem global_cylinder_volume_bound :
    letI := realAtlas c
    letI := realManifold c
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (p : Base m) (r : ℝ), 0 < r →
      (globalMetric c).volumeMeasure (Prod.fst ⁻¹' ball p r) ≤
        A * ENNReal.ofReal (r ^ (2*m)) := by
  let _ := realAtlas c
  let _ := realManifold c
  obtain ⟨A,hA,ha⟩ := patch_volume_bound c
    (show affine ∈ atlas ℂ (OnePoint ℂ) from Or.inl rfl)
  obtain ⟨B,hB,hb⟩ := patch_volume_bound c
    (show polar ∈ atlas ℂ (OnePoint ℂ) from Or.inr rfl)
  refine ⟨A+B, ENNReal.add_ne_top.mpr ⟨hA,hB⟩,?_⟩
  intro p r hr
  have hs : Prod.fst ⁻¹' ball p r ⊆
      (patch c affine).symm '' cylinder c p r ∪
      (patch c polar).symm '' cylinder c p r := by
    rintro ⟨x,y⟩ hx
    by_cases h : y ∈ affine.symm '' closedBall (0 : ℂ) 1
    · obtain ⟨z,hz,rfl⟩ := h
      exact Or.inl (patch_mem c x hx z hz)
    · have h' : y ∈ polar.symm '' ball (0 : ℂ) 1 := by rwa [hemisphere_partition]
      obtain ⟨z,hz,rfl⟩ := h'
      exact Or.inr (patch_mem c x hx z (ball_subset_closedBall hz))
  rw [add_mul]
  exact (measure_mono hs).trans
    ((measure_union_le _ _).trans (add_le_add (ha p r hr) (hb p r hr)))


section ProductDistance

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- The Riemannian volume constructed in the original product topology. -/
abbrev globalVolume : Measure Z := by
  let _ := realAtlas c
  let _ := realManifold c
  exact (globalMetric c).volumeMeasure

/-- Any metric under which the horizontal projection is nonexpanding
has the same cylinder estimate, in particular the intrinsic metric. -/
theorem global_volume_bound_of_projection [MetricSpace Z]
    (hproj : ∀ x y : Z, dist x.1 y.1 ≤ dist x y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : Z, ∀ r : ℝ, 0 < r →
      (globalVolume c (ball p r)).toReal ≤ A * r ^ (2*m) := by
  obtain ⟨A,hA,h⟩ := global_cylinder_volume_bound c
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro p r hr
  have hs : ball p r ⊆ Prod.fst ⁻¹' ball p.1 r := fun x hx =>
    mem_ball.mpr ((hproj x p).trans_lt (mem_ball.mp hx))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top)
    ((measure_mono hs).trans (h p.1 r hr))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at ht

/-- The projection estimate by itself rules out maximal growth. -/
theorem global_not_maximal_volume_growth_of_projection [MetricSpace Z]
    (hproj : ∀ x y : Z, dist x.1 y.1 ≤ dist x y) :
    ¬ MaximalVolumeGrowth (globalVolume c) (m+1) := by
  obtain ⟨A,hA,hu⟩ := global_volume_bound_of_projection c hproj
  rintro ⟨p,b,hb,hl⟩
  let r := A / b + 1
  have hr : 0 < r := by unfold r; positivity
  have h := (hl r hr).trans (hu p r hr)
  rw [show 2*(m+1) = 2 + 2*m by omega, pow_add, ← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h (pow_pos hr _)
  have h₁ : 1 ≤ r := le_add_of_nonneg_left (div_nonneg hA hb.le)
  have h₂ : A / b < r := lt_add_one _
  have h₃ : A < r * b := (div_lt_iff₀ hb).mp h₂
  have h₄ : r * b ≤ b * r^2 := by
    rw [mul_comm r b]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hb.le
  exact (lt_of_lt_of_le h₃ h₄).not_ge h'

/-- Uniform growth of order at most twice the complex dimension of the
Euclidean factor, including all positive radii and all centers. -/
theorem global_volume_bound :
    letI := realAtlas c
    letI := realManifold c
    letI := productMetric (Base m) (OnePoint ℂ)
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : Z, ∀ r : ℝ, 0 < r →
      ((globalMetric c).volumeMeasure (ball p r)).toReal ≤ A * r ^ (2*m) := by
  let _ := realAtlas c
  let _ := realManifold c
  let _ := productMetric (Base m) (OnePoint ℂ)
  exact global_volume_bound_of_projection c dist_fst_le

/-- This Riemannian volume has nonmaximal growth in complex dimension
`m+1`, even when the horizontal factor is a point. -/
theorem global_not_maximal_volume_growth :
    letI := realAtlas c
    letI := realManifold c
    letI := productMetric (Base m) (OnePoint ℂ)
    ¬ MaximalVolumeGrowth (globalMetric c).volumeMeasure (m+1) := by
  let _ := realAtlas c
  let _ := realManifold c
  let _ := productMetric (Base m) (OnePoint ℂ)
  exact global_not_maximal_volume_growth_of_projection c dist_fst_le

end ProductDistance

end KahlerRigidity.CompactFactor.ProjectiveLine
