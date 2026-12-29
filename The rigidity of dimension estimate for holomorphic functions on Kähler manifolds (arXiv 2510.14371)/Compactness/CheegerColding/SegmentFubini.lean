import CheegerColding.SegmentMinimum
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

/-!
# Integrating the two half-segment estimates

Reverse the interpolation parameter on the first half. The resulting
integral has the same form as the second half with the endpoints swapped.
Tonelli then reduces both estimates to the one-sided hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [SFinite μ] {f : X → ℝ≥0∞} {A B : Set X} {C : ℝ≥0∞}

def segmentSecondHalf (f : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ∫⁻ t in Icc (1/2 : ℝ) 1, segmentMinimum f x y t ∂volume

theorem segment_split_integral (hf : LowerSemicontinuous f) (x y : X) :
    (∫⁻ t in Ioo (0 : ℝ) 1, segmentMinimum f x y t ∂volume) ≤
      segmentSecondHalf f x y + segmentSecondHalf f y x := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (1/2 : ℝ) 1 ∪ Icc 0 (1/2 : ℝ) := by
    intro t ht
    rcases le_total (1/2 : ℝ) t with h | h
    · exact Or.inl ⟨h, ht.2.le⟩
    · exact Or.inr ⟨ht.1.le, h⟩
  have hpre : (fun t : ℝ => 1-t) ⁻¹' Icc 0 (1/2 : ℝ) = Icc (1/2 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm : Measurable (segmentMinimum f x y) :=
    (measurable_segmentMinimum_of_lowerSemicontinuous hf).comp (measurable_prodMk_left (x := (x, y)))
  have href := (volume.measurePreserving_sub_left (1 : ℝ)).setLIntegral_comp_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1/2)) hm
  change (∫⁻ t in (fun s : ℝ => 1-s) ⁻¹' Icc 0 (1/2 : ℝ),
    segmentMinimum f x y (1-t) ∂volume) = _ at href
  rw [hpre] at href
  simp_rw [segmentMinimum_swap f x y (1-_), sub_sub_cancel] at href
  exact (lintegral_mono_set hsub).trans
    ((lintegral_union_le _ _ _).trans_eq (congrArg (_ + ·) href.symm))

private theorem segmentSecondHalf_bound (hf : LowerSemicontinuous f) (hA : MeasurableSet A)
    (h : ∀ x ∈ A, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in B, segmentMinimum f x y t ∂μ) ≤ C) :
    (∫⁻ x in A, ∫⁻ y in B, segmentSecondHalf f x y ∂μ ∂μ) ≤
      μ A * (C * ENNReal.ofReal (1/2)) := by
  rw [mul_comm (μ A), ← setLIntegral_const]
  apply setLIntegral_mono' hA
  intro x hx
  have hm : Measurable (Function.uncurry (segmentMinimum f x)) :=
    (measurable_segmentMinimum_of_lowerSemicontinuous hf).comp
      ((measurable_const (a := x) |>.prodMk measurable_fst).prodMk measurable_snd)
  unfold segmentSecondHalf
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Icc (1/2 : ℝ) 1, C ∂volume := setLIntegral_mono' measurableSet_Icc (h x hx)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, show (1 : ℝ) - 1/2 = 1/2 by norm_num]

/-- The half-length of the integration interval is retained. -/
theorem segment_fubini_sharp_lsc (hf : LowerSemicontinuous f) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ x ∈ A, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in B, segmentMinimum f x y t ∂μ) ≤ C)
    (h₂ : ∀ y ∈ B, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ x in A, segmentMinimum f y x t ∂μ) ≤ C) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0 : ℝ) 1,
      segmentMinimum f x y t ∂volume ∂μ ∂μ) ≤
      (μ A + μ B) * C * ENNReal.ofReal (1/2) := by
  have hm : Measurable (Function.uncurry (segmentSecondHalf f)) :=
    (measurable_segmentMinimum_of_lowerSemicontinuous hf).lintegral_prod_right'
  have hs : Measurable (Function.uncurry (fun x y => segmentSecondHalf f y x)) :=
    hm.comp measurable_swap
  have hmx (x : X) : Measurable (segmentSecondHalf f x) :=
    hm.comp (measurable_prodMk_left (x := x))
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, segmentSecondHalf f x y + segmentSecondHalf f y x ∂μ ∂μ :=
      lintegral_mono fun x => lintegral_mono fun y => segment_split_integral hf x y
    _ = (∫⁻ x in A, ∫⁻ y in B, segmentSecondHalf f x y ∂μ ∂μ) +
        (∫⁻ y in B, ∫⁻ x in A, segmentSecondHalf f y x ∂μ ∂μ) := by
      simp_rw [lintegral_add_left (hmx _)]
      rw [lintegral_add_left hm.lintegral_prod_right, lintegral_lintegral_swap hs.aemeasurable]
    _ ≤ _ := by
      rw [mul_assoc (μ A + μ B), add_mul]
      exact add_le_add (segmentSecondHalf_bound hf hA h₁) (segmentSecondHalf_bound hf hB h₂)

/-- The full segment bound from one-sided estimates at either endpoint. -/
theorem segment_fubini_lsc (hf : LowerSemicontinuous f) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ x ∈ A, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in B, segmentMinimum f x y t ∂μ) ≤ C)
    (h₂ : ∀ y ∈ B, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ x in A, segmentMinimum f y x t ∂μ) ≤ C) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0 : ℝ) 1,
      segmentMinimum f x y t ∂volume ∂μ ∂μ) ≤ (μ A + μ B) * C :=
  (segment_fubini_sharp_lsc hf hA hB h₁ h₂).trans
    (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (by norm_num)))

theorem segment_fubini_sharp (hf : Continuous f) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ x ∈ A, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in B, segmentMinimum f x y t ∂μ) ≤ C)
    (h₂ : ∀ y ∈ B, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ x in A, segmentMinimum f y x t ∂μ) ≤ C) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0 : ℝ) 1,
      segmentMinimum f x y t ∂volume ∂μ ∂μ) ≤
      (μ A + μ B) * C * ENNReal.ofReal (1/2) :=
  segment_fubini_sharp_lsc hf.lowerSemicontinuous hA hB h₁ h₂

theorem segment_fubini (hf : Continuous f) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ∀ x ∈ A, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ y in B, segmentMinimum f x y t ∂μ) ≤ C)
    (h₂ : ∀ y ∈ B, ∀ t ∈ Icc (1/2 : ℝ) 1,
      (∫⁻ x in A, segmentMinimum f y x t ∂μ) ≤ C) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0 : ℝ) 1,
      segmentMinimum f x y t ∂volume ∂μ ∂μ) ≤ (μ A + μ B) * C :=
  segment_fubini_lsc hf.lowerSemicontinuous hA hB h₁ h₂

end CheegerColding
