import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Radial transport plans from tangent space

A single description of the volume in a ball about the pole suffices.
Restrict the joint distribution by its first coordinate to handle any
smaller source region, even when it has a different center.
-/

noncomputable section
namespace CheegerColding

open MeasureTheory Metric Set
open scoped ENNReal

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace V]

/-- Lift a dominated dilation of a parameter measure to a transport plan
in the manifold. Only almost everywhere measurability is needed. -/
theorem radial_transport {μ : Measure X} {ν : Measure V}
    {e : V → X} {f : V → V} {z : X} {t : ℝ} {c : ℝ≥0∞}
    (he : AEMeasurable e ν) (hf : Measurable f)
    (hdom : ν.map f ≤ c • ν)
    {A B : Set X} (hA : MeasurableSet A) (hsub : A ⊆ B)
    (hmap : ν.map e = μ.restrict B)
    (hgeo : ∀ᵐ v ∂ν, dist (e v) (e (f v)) = (1-t) * dist (e v) z ∧
      dist (e (f v)) z = t * dist (e v) z) :
    ∃ π : Measure (X × X), π.map Prod.fst = μ.restrict A ∧
      π.map Prod.snd ≤ c • μ.restrict B ∧
      ∀ᵐ p ∂π, dist p.1 p.2 = (1-t) * dist p.1 z ∧ dist p.2 z = t * dist p.1 z := by
  have hd : AEMeasurable e (ν.map f) := he.mono_ac
    ((Measure.absolutelyContinuous_of_le hdom).trans Measure.smul_absolutelyContinuous)
  let F : V → X × X := fun v => (e v, e (f v))
  have hF : AEMeasurable F ν := he.prodMk (hd.comp_aemeasurable hf.aemeasurable)
  let π := ν.map F
  refine ⟨π.restrict (Prod.fst ⁻¹' A),?_,?_,?_⟩
  · rw [← Measure.restrict_map measurable_fst hA]
    have hh : π.map Prod.fst = ν.map e :=
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF
    rw [hh,hmap,Measure.restrict_restrict_of_subset hsub]
  · have hh : π.map Prod.snd = (ν.map f).map e := by
      rw [AEMeasurable.map_map_of_aemeasurable hd hf.aemeasurable]
      exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF
    have hm := Measure.map_mono (Measure.restrict_le_self (μ := π)
      (s := Prod.fst ⁻¹' A)) measurable_snd
    rw [hh] at hm
    have hle := Measure.map_mono_of_aemeasurable hdom (he.mono_ac Measure.smul_absolutelyContinuous)
    rw [Measure.map_smul,hmap] at hle
    exact hm.trans hle
  · apply ae_restrict_of_ae
    apply (ae_map_iff hF _).mpr hgeo
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))

end CheegerColding
