import PoincareLib.Geometry.Riemannian.Comparison.Volume.Polar.Density

/-!
# Change of variables on the minimizing domain

We work on the ambient tangent space with the restricted volume density.
This lets radial dilations act on the same domain of definition even when
the exponential is smooth only on a ball. The cover may miss a null set.
-/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace KahlerRigidity.CheegerColding

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

local notation "E" => EuclideanSpace ℝ (Fin n)

omit [MeasurableSpace M] [BorelSpace M] [T3Space M] in
/-- The Riemannian density is measurable for volume restricted to the chart domain. -/
theorem exponentialVolume_density_aemeasurable
    (g : PoincareMT.RiemannianMetric n M) {R : ℝ} {e : E → M} {U : Set E}
    (hU : MeasurableSet U) (hsub : U ⊆ Metric.ball 0 R)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) :
    AEMeasurable (fun x => ENNReal.ofReal (g.pullbackVolumeDensity e x))
      (volume.restrict U) := by
  have hd : ContinuousOn (g.pullbackVolumeDensity e) U := fun x hx =>
    (g.continuousAt_pullbackVolumeDensity_of_contMDiffAt
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx)))).continuousWithinAt
  exact (ENNReal.continuous_ofReal.comp_continuousOn hd).aemeasurable hU

omit [T3Space M] in
/-- Arbitrary values assigned outside the smooth domain do not affect measurability
for the restricted density. -/
theorem exponentialVolume_aemeasurable
    (g : PoincareMT.RiemannianMetric n M) {R : ℝ} {e : E → M} {U : Set E}
    (hU : MeasurableSet U) (hsub : U ⊆ Metric.ball 0 R)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) :
    AEMeasurable e ((volume.restrict U).withDensity
      (fun x => ENNReal.ofReal (g.pullbackVolumeDensity e x))) :=
  ((he.continuousOn.mono hsub).aemeasurable hU).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- An injective smooth chart covering the intrinsic ball up to a null set sends
the restricted metric density to Riemannian volume on the ball. -/
theorem exponentialVolume_map
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ} {e : E → M} {U : Set E}
    (hU : MeasurableSet U) (hsub : U ⊆ Metric.ball 0 R)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (hinj : InjOn e U)
    (hnull : g.volumeMeasure (g.ball p R \ (e '' U)) = 0)
    (hmaps : e '' U ⊆ g.ball p R) :
    Measure.map e ((volume.restrict U).withDensity
      (fun x => ENNReal.ofReal (g.pullbackVolumeDensity e x))) =
      g.volumeMeasure.restrict (g.ball p R) := by
  have hae : e '' U =ᵐ[g.volumeMeasure] g.ball p R :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hmaps, measure_empty], hnull⟩
  rw [← Measure.restrict_congr_set hae]
  ext s hs
  have hpre : MeasurableSet (e ⁻¹' s ∩ U) := by
    rw [inter_comm, ← Subtype.image_preimage_val U (e ⁻¹' s)]
    exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp (he.continuousOn.mono hsub)).measurable hs)
  rw [Measure.map_apply_of_aemeasurable (exponentialVolume_aemeasurable g hU hsub he) hs,
    ← restrict_withDensity hU, Measure.restrict_apply' hU, withDensity_apply _ hpre,
    ← g.volumeMeasure_image_eq_lintegral_of_mdifferentiableAt_injOn hpre
      (fun x hx => (he.contMDiffAt
        (Metric.isOpen_ball.mem_nhds (hsub hx.2))).mdifferentiableAt (by simp))
      (hinj.mono inter_subset_right),
    image_preimage_inter, Measure.restrict_apply hs]

end KahlerRigidity.CheegerColding
