import KahlerRigidity.CheegerColding.MeasureContraction
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Radial transport plans from tangent space

A single description of the volume in a ball about the pole suffices.
Restrict the joint distribution by its first coordinate to handle any
smaller source region, even when it has a different center.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Set
open scoped ENNReal

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace V]

/-- Lift a dominated dilation of a parameter measure to a transport plan
in the manifold. Only almost everywhere measurability is needed. -/
theorem radial_transport {μ : Measure X} {ν : Measure V}
    {e : V → X} {f : V → V} {z : X} {s : ℝ} {c : ℝ≥0∞} (hc : c ≠ 0)
    (he : AEMeasurable e ν) (hf : Measurable f)
    (hdom : c • ν.map f ≤ ν)
    {A B : Set X} (hA : MeasurableSet A) (hsub : A ⊆ B)
    (hmap : ν.map e = μ.restrict B)
    (hgeo : ∀ᵐ v ∂ν, dist (e v) (e (f v)) = s * dist (e v) z ∧
      dist (e (f v)) z = (1-s) * dist (e v) z) :
    ∃ π : Measure (X × X), π.map Prod.fst = μ.restrict A ∧
      c • π.map Prod.snd ≤ μ ∧
      ∀ᵐ p ∂π, dist p.1 p.2 = s * dist p.1 z ∧ dist p.2 z = (1-s) * dist p.1 z := by
  have hd : AEMeasurable e (ν.map f) := he.mono_ac
    ((Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hdom))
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
    apply Measure.le_iff.mpr
    intro T hT
    have hle := Measure.map_mono_of_aemeasurable hdom he
    rw [Measure.map_smul,hmap] at hle
    exact (mul_le_mul_right (Measure.le_iff'.mp hm T) c).trans
      (Measure.le_iff'.mp (hle.trans Measure.restrict_le_self) T)
  · apply ae_restrict_of_ae
    apply (ae_map_iff hF _).mpr hgeo
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))

end KahlerRigidity.CheegerColding
