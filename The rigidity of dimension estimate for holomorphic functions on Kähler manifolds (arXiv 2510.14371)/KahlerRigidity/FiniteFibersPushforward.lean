import KahlerRigidity.FiniteFibersRegular

/-!
# Change of variables on a regular branch

On a measurable sheet where the regular points map injectively, the
pushforward weighted by the Jacobian is the restriction of Euclidean
volume to the occupied part of the target.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ENNReal
open KahlerRigidity.CheegerColding
local notation "Iₙ" => 𝓘(ℂ,E)

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

def baseMeasure (e : Fin m ≃ Idx) : Measure E :=
  volume.map (realCoords e).symm

theorem baseMeasure_apply (e : Fin m ≃ Idx) {t : Set E} (ht : MeasurableSet t) :
    baseMeasure e t = volume (realCoords e '' t) := by
  rw [baseMeasure,Measure.map_apply (realCoords e).symm.continuous.measurable ht]
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]

instance (e : Fin m ≃ Idx) : (baseMeasure e).IsOpenPosMeasure :=
  (realCoords e).symm.continuous.isOpenPosMeasure_map (realCoords e).symm.surjective

instance (e : Fin m ≃ Idx) : IsLocallyFiniteMeasure (baseMeasure e) := by
  constructor
  intro x
  obtain ⟨t,ht,hc⟩ := exists_compact_mem_nhds x
  refine ⟨t,hc,?_⟩
  rw [baseMeasure_apply e ht.measurableSet]
  exact (ht.image (realCoords e).continuous).measure_lt_top

theorem area_map (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hf : HolomorphicTuple K F) (hh : MDifferentiable Iₙ Iₙ F)
    (e : Fin m ≃ Idx) {s : Set X} (hs : MeasurableSet s)
    (hinj : InjOn F (s ∩ HolomorphicImage.regular F)) :
    Measure.map F ((g.volumeMeasure.restrict s).withDensity
      (fun y => ENNReal.ofReal (Real.sqrt (jacSq D F y)))) =
      (baseMeasure e).restrict (F '' (s ∩ HolomorphicImage.regular F)) := by
  have hF := hh.continuous.measurable
  have ht := hs.inter (HolomorphicImage.regular_open hh).measurableSet
  have hm := ht.image_of_measurable_injOn hF hinj
  ext t htm
  rw [Measure.map_apply hF htm,withDensity_apply _ (hF htm),
    Measure.restrict_restrict (hF htm),Measure.restrict_apply htm,
    regular_area K ha hdim hf hh e ((hF htm).inter hs) (hinj.mono (by grind)),
    baseMeasure_apply e (htm.inter hm),inter_assoc,image_comp,image_preimage_inter]

theorem branch_integral (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hf : HolomorphicTuple K F) (hh : MDifferentiable Iₙ Iₙ F)
    (e : Fin m ≃ Idx) {s : Set X} (hs : MeasurableSet s)
    (hinj : InjOn F (s ∩ HolomorphicImage.regular F))
    {φ : E → ℝ} (hφ : Continuous φ)
    (hi : IntegrableOn φ (F '' (s ∩ HolomorphicImage.regular F)) (baseMeasure e)) :
    IntegrableOn (fun x => Real.sqrt (jacSq D F x) * φ (F x)) s g.volumeMeasure ∧
    (∫ x in s, Real.sqrt (jacSq D F x) * φ (F x) ∂g.volumeMeasure) =
      ∫ z in F '' (s ∩ HolomorphicImage.regular F), φ z ∂baseMeasure e := by
  have hF := hh.continuous.measurable
  have hJ := (jacSq_smooth K hf).continuous.sqrt.measurable.ennreal_ofReal
  have hmap := area_map K ha hdim hf hh e hs hinj
  unfold IntegrableOn at *
  rw [← hmap,integrable_map_measure hφ.aestronglyMeasurable hF.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hJ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [← hmap,integral_map hF.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hJ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul,Function.comp_apply] at hi ⊢
  exact ⟨hi,trivial⟩


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
