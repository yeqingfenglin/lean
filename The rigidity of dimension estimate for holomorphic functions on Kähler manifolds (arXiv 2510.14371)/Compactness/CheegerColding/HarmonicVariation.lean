import CheegerColding.WeightedGreen
import CheegerColding.WeightedVariation
import CheegerColding.SmoothBallCutoff

/-!
# A uniform variation bound for localized harmonic coordinates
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
  [ProperSpace X]

def variationCost (j : ℕ) (C L : ℝ) := (j : ℝ) * coefficientCost C L (2*fixedProfile.L)

theorem HarmonicCoordinates.variation (h : HarmonicCoordinates D o L η u)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hL : 0 ≤ L) (hC : GramBounds j L C) :
    ∃ W : X → ℝ, WeightedVariation g.volumeMeasure o 5 (valueVector u) W C (variationCost j C L) ∧
      ∀ x ∈ ball o 1, W x = gramWeight (gramField D u x) := by
  obtain ⟨χ,hχ,_,hs,hq,h₁,hg⟩ := fixedProfile.smooth_cutoff D hd o 1
  have hs' : tsupport χ ⊆ ball o 5 := hs.trans (closedBall_subset_ball (by norm_num))
  have hU := valueVector_smooth h.smooth
  refine ⟨weightedDensity D u χ,⟨hU.continuous,
    (weightedDensity_smooth D h.smooth hχ).continuous,?_,?_,?_⟩,?_⟩
  · intro x hx
    have hw := gramWeight_nonneg (gramField D u x)
    refine ⟨mul_nonneg (hq x).1 hw,?_⟩
    exact (mul_le_of_le_one_left hw (hq x).2).trans
      (hC.weight _ (gramField_bound D hL (fun i => h.lip i x hx)))
  · have := fixedProfile.pos
    have := hC.pos
    unfold variationCost coefficientCost
    positivity
  · intro ψ hψ hψ' v hv
    have hw := hψ.contMDiff.comp hU
    have ht := MeanBound.sum (F := fun i x => weightedCoefficient D u χ v i x *
      mvfderiv (𝓡 (m+1)) (ψ ∘ valueVector u) x (D.gradient (u i) x))
      (h.weighted_mean hL hC hχ hs' hq hg hw (fun x => hψ' _) hv)
    simp_rw [weighted_chain D h.smooth hψ,Fintype.card_fin] at ht
    exact ht.le
  · intro x hx
    rw [weightedDensity,h₁ _ (ball_subset_closedBall hx),one_mul]

end CheegerColding