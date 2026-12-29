import CheegerColding.RadialCost
import CheegerColding.MeanBound

/-!
# Selection with both endpoint and segment errors

An endpoint is required to have small value error as well as small
total joining cost. A measurable penalty separately enforces radial
regularity and the estimate for the velocity defect.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A V : Set X}

theorem select_endpoint {f : X → ℝ≥0∞} (hf : Measurable f) (hA : MeasurableSet A)
    {β : ℝ} (hβ : 0 < β) {T : X → X → ℝ≥0∞}
    (hV : μ V ≠ ⊤) (hA' : μ A ≠ ⊤)
    (hi : (∫⁻ x in A, f x ∂μ) ≤ ENNReal.ofReal (β/2) * μ A)
    (ht : (∫⁻ x in A, ∫⁻ z in V, T x z ∂μ ∂μ) < μ A * μ V * ENNReal.ofReal (β/2)) :
    ∃ x ∈ A, f x ≤ ENNReal.ofReal β ∧
        (∫⁻ z in V, T x z ∂μ) ≤ ENNReal.ofReal β * μ V := by
  have h₁ : (∫⁻ x in A, f x * μ V + (∫⁻ z in V, T x z ∂μ) ∂μ) <
      ENNReal.ofReal β * μ V * μ A := by
    rw [lintegral_add_left (hf.mul_const _),lintegral_mul_const _ hf]
    have hh := mul_le_mul_left hi (μ V)
    apply lt_of_lt_of_eq (ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top (by finiteness) hh) hh ht)
    rw [show ENNReal.ofReal (β/2)*μ A*μ V + μ A*μ V*ENNReal.ofReal (β/2) =
        (ENNReal.ofReal (β/2)+ENNReal.ofReal (β/2))*μ V*μ A by ring,
      ← ENNReal.ofReal_add (half_pos hβ).le (half_pos hβ).le,add_halves]
  by_contra! hn
  apply h₁.not_ge
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hA
  intro x hx
  by_cases he : f x ≤ ENNReal.ofReal β
  · exact (hn x hx he).le.trans le_add_self
  · exact (mul_le_mul_left (le_of_not_ge he) _).trans le_self_add

theorem MeanBound.lintegral {f : X → ℝ} {δ : ℝ} (h : MeanBound μ V f δ)
    (hV : μ V ≠ ⊤) (hn : ∀ᵐ x ∂μ.restrict V, 0 ≤ f x) (hδ : 0 ≤ δ) :
    (∫⁻ x in V, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal δ * μ V := by
  have hi := ENNReal.ofReal_le_ofReal h.le
  rwa [ofReal_integral_eq_lintegral_ofReal h.integrable hn,ENNReal.ofReal_mul hδ,
    Measure.real,ENNReal.ofReal_toReal hV] at hi

theorem MeanBound.penalty {P : X → Prop} {f : X → ℝ} {δ : ℝ} (h : MeanBound μ V f δ)
    (hV : μ V ≠ ⊤) (hn : ∀ᵐ x ∂μ.restrict V, 0 ≤ f x) (hδ : 0 ≤ δ)
    (hp : ∀ᵐ x ∂μ.restrict V, P x) :
    ∃ G : X → ℝ≥0∞, Measurable G ∧ (∀ x, G x ≠ ⊤ → P x ∧ f x ≤ (G x).toReal) ∧
      (∫⁻ x in V, G x ∂μ) ≤ ENNReal.ofReal δ * μ V := by
  have hm := ENNReal.measurable_ofReal.comp_aemeasurable h.integrable.aemeasurable
  let g := hm.mk _
  have he : ∀ᵐ x ∂μ.restrict V, P x ∧ ENNReal.ofReal (f x) = g x := hp.and hm.ae_eq_mk
  obtain ⟨G,hG,hg,hgood,hi⟩ := null_penalty he hm.measurable_mk
  refine ⟨G,hG,fun x hx => ⟨(hgood x hx).1,?_⟩,?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal hx).mp ((hgood x hx).2.le.trans (hg x))
  · rw [hi,← lintegral_congr_ae hm.ae_eq_mk]
    exact h.lintegral hV hn hδ

end CheegerColding