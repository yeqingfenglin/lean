import CheegerColding.SegmentMinimum
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integration over pairs a short distance apart

A distance cutoff on the product gives measurability in the moving
center. Swapping the endpoints trades an integral over moving balls
for an ordinary integral with a ball-volume weight.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {A B : Set X} {f : X → X → ℝ≥0∞} {s : ℝ}

def nearPair {X : Type*} [MetricSpace X] (s : ℝ) (f : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  (ball x s).indicator (f x) y

theorem measurable_nearPair (s : ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (nearPair s f)) := by
  let U : Set (X × X) := {z | dist z.2 z.1 < s}
  have hm : MeasurableSet U :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact hf.indicator hm

omit [SecondCountableTopology X] in
theorem lintegral_nearPair (μ : Measure X) (s : ℝ) (f : X → X → ℝ≥0∞) (x : X) :
    (∫⁻ y, nearPair s f x y ∂μ) = ∫⁻ y in ball x s, f x y ∂μ :=
  lintegral_indicator measurableSet_ball _

omit [SecondCountableTopology X] in
theorem setLIntegral_nearPair (μ : Measure X) (s : ℝ) (f : X → X → ℝ≥0∞) (x : X) (B : Set X) :
    (∫⁻ y in B, nearPair s f x y ∂μ) = ∫⁻ y in ball x s ∩ B, f x y ∂μ := by
  rw [lintegral_nearPair,Measure.restrict_restrict measurableSet_ball]

theorem measurable_lintegral_ball (μ : Measure X) [SFinite μ] (s : ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫⁻ y in ball x s, f x y ∂μ) := by
  simp_rw [← lintegral_nearPair]
  exact (measurable_nearPair s hf).lintegral_prod_right

omit [SecondCountableTopology X] in
theorem lintegral_nearPair_mono (μ : Measure X) (f : X → X → ℝ≥0∞)
    (hA : MeasurableSet A) (hAB : A ⊆ B) (h : ∀ x ∈ A, ball x s ⊆ B) :
    (∫⁻ x in A, ∫⁻ y in ball x s, f x y ∂μ ∂μ) ≤
      ∫⁻ x in B, ∫⁻ y in B, nearPair s f x y ∂μ ∂μ := by
  refine le_trans ?_ (lintegral_mono_set hAB)
  apply setLIntegral_mono' hA
  intro x hx
  rw [setLIntegral_nearPair,inter_eq_left.mpr (h x hx)]

theorem integral_moving_ball_le {g : X → ℝ≥0∞} (hg : Measurable g)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : ∀ x ∈ A, ball x s ⊆ B)
    {V : ℝ≥0∞} (hV : ∀ x : X, μ (ball x s) ≤ V) :
    (∫⁻ x in A, ∫⁻ y in ball x s, g y ∂μ ∂μ) ≤ V * ∫⁻ y in B, g y ∂μ := by
  let H := nearPair s (fun _ : X => g)
  have hm : Measurable (Function.uncurry H) := measurable_nearPair s (hg.comp measurable_snd)
  have he : (∫⁻ x in A, ∫⁻ y in ball x s, g y ∂μ ∂μ) =
      ∫⁻ x in A, ∫⁻ y in B, H x y ∂μ ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    unfold H
    rw [setLIntegral_nearPair,inter_eq_left.mpr (h x hx)]
  rw [he,lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul _ hg]
  apply setLIntegral_mono' hB
  intro y _
  have he' : (fun x => H x y) = (ball y s).indicator (fun _ => g y) := by
    ext x
    simp only [H,nearPair,indicator,mem_ball,dist_comm x y]
  rw [he',lintegral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
    setLIntegral_const,mul_comm (g y)]
  exact mul_le_mul_left ((measure_mono inter_subset_left).trans (hV y)) _

end CheegerColding
