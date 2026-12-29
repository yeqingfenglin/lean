import CheegerColding.HarmonicVariation
import CheegerColding.WeightedAverage
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Controlling small image sets under a harmonic coordinate map
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {j : ℕ} {o : X} {u : Fin j → X → ℝ} {L η R C : ℝ}
  {χ : X → ℝ} {v : Fin j → ℝ}
  [ProperSpace X] {ρ δ : ℝ} {S : Set X} {F Ω : Set (Fin j → ℝ)}

private theorem smooth_volume_test (hΩ : IsOpen Ω) (hF : IsClosed F) (hs : F ⊆ Ω) :
    ∃ ψ : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ z, ψ z ∈ Icc 0 1) ∧
      Function.support ψ ⊆ Ω ∧ ∀ z ∈ F, ψ z = 1 := by
  obtain ⟨ψ,hψ,hq,h,ht⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ,Fin j → ℝ) hΩ hF hs
  exact ⟨ψ,hψ.contDiff,fun z => hq (mem_range_self _),h.subset,fun z => (ht z).mp⟩

private theorem test_gram_error (hδ : 0 < δ)
    (hg : ∀ G : GramArray j, ‖G - gramUnit j‖ < δ → 1/2 ≤ gramWeight G)
    (G : GramArray j) :
    (1:ℝ) ≤ 2 * gramWeight G + δ⁻¹ * ‖G - gramUnit j‖ := by
  rcases lt_or_ge ‖G - gramUnit j‖ δ with h|h
  · exact (show 1 ≤ 2 * gramWeight G by linarith only [hg G h]).trans
      (le_add_of_nonneg_right (by positivity))
  rw [← div_eq_inv_mul]
  exact ((one_le_div hδ).mpr h).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (gramWeight_nonneg _)))

def targetBall (j : ℕ) (ρ : ℝ) := volume.real (ball (0 : Fin j → ℝ) ρ)

theorem targetBall_pos (j : ℕ) (hρ : 0 < ρ) : 0 < targetBall j ρ :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne

theorem HarmonicCoordinates.preimage_bound (h : HarmonicCoordinates D o L η u)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hL : 0 ≤ L) (hC : GramBounds j L C) (hδ : 0 < δ)
    (hg : ∀ G : GramArray j, ‖G - gramUnit j‖ < δ → 1/2 ≤ gramWeight G) (hρ : 0 < ρ)
    (hΩ : IsOpen Ω) (hf : volume Ω ≠ ⊤) (hF : IsClosed F) (hs : F ⊆ Ω)
    (hS : MeasurableSet S) (hB : S ⊆ ball o 1) (hm : MapsTo (valueVector u) S F) :
    g.volumeMeasure.real S ≤
      (2 * (C * volume.real Ω / targetBall j ρ + variationCost j C L * ρ) + δ⁻¹ * η) *
      g.volumeMeasure.real (ball o 5) := by
  obtain ⟨W,hW,he⟩ := h.variation hd hL hC
  obtain ⟨ψ,hψ,hq,hs',h₁⟩ := smooth_volume_test hΩ hF hs
  have ht := hW.average hψ hq hΩ.measurableSet hs' hf hρ
  have ht' := (ht.mul (by norm_num : (0:ℝ) ≤ 2)).add (h.gram.mul (inv_nonneg.mpr hδ.le))
  have hi : IntegrableOn (S.indicator (fun _ => (1:ℝ))) (ball o 5) g.volumeMeasure :=
    (integrableOn_const measure_ball_lt_top.ne).indicator hS
  have ha := ht'.mono measurableSet_ball hi (by
    intro x hx
    by_cases hx' : x ∈ S
    · rw [indicator_of_mem hx',h₁ _ (hm hx'),mul_one,he x (hB hx')]
      exact test_gram_error hδ hg _
    rw [indicator_of_notMem hx']
    exact add_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (hW.range x hx).1 (hq _).1)) (by positivity))
  have hb := ha.le
  rw [setIntegral_indicator hS,inter_eq_self_of_subset_right
    (hB.trans (ball_subset_ball (by norm_num : (1:ℝ) ≤ 5))),
    setIntegral_const,smul_eq_mul,mul_one] at hb
  exact hb

end CheegerColding