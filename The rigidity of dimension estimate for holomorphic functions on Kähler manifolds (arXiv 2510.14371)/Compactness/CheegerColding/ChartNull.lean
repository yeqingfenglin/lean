import CheegerColding.BiChart
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Null sets in a bi-Lipschitz chart

Mutual absolute continuity is required only in the directions used
for each comparison.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] {S : Set X} {f : X → Y} {n : ℕ} {D : ℝ}
  {μ : Measure X} {ν : Measure Y}

theorem BiLipOn.image_null (h : BiLipOn D S f) (hD : 0 ≤ D)
    (hμ : (μH[(n:ℝ)] : Measure X) ≪ μ) (hν : ν ≪ μH[(n:ℝ)])
    (A : Set X) (ha : A ⊆ S) (hz : μ A = 0) : ν (f '' A) = 0 := by
  apply hν
  have ht := ((h.mono ha le_rfl).lipschitz hD).hausdorffMeasure_image_le
    (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  rw [hμ hz,mul_zero] at ht
  exact nonpos_iff_eq_zero.mp ht

theorem BiLipOn.ae_preimage (h : BiLipOn D S f) (hD : 0 ≤ D)
    (hμ : μ ≪ μH[(n:ℝ)]) (hν : (μH[(n:ℝ)] : Measure Y) ≪ ν)
    {P : Y → Prop} (hp : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, x ∈ S → P (f x) := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]
  let _ : Nonempty X := ⟨hS.choose⟩
  obtain ⟨g,hg,hg'⟩ := h.inverse
  rw [ae_iff] at hp ⊢
  apply measure_mono_null _ (hg'.image_null hD hν hμ (f '' S ∩ {y | ¬P y})
    inter_subset_left (measure_mono_null inter_subset_right hp))
  intro x hx
  obtain ⟨hx,hp⟩ := Classical.not_imp.mp hx
  exact ⟨f x,⟨⟨x,hx,rfl⟩,hp⟩,hg hx⟩

end CheegerColding
