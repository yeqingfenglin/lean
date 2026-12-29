import CheegerColding.DyadicPair
import CheegerColding.BiChart

/-!
# Bi-Lipschitz bounds on every pair of good centers

Two simultaneous Taylor estimates via one nearby endpoint replace
a direct Taylor estimate along a possibly exceptional direction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {n : ℕ}
  {S : Set X} {f : X → Y} {E : X → ℝ} {K α τ δ c : ℝ}

theorem biLipOn_of_cost (he : Continuous E) (hK : 0 < K) (ha : 0 < α)
    (ha' : α ≤ 1/4) (hu : 1+16*α ≤ K) (hl : 1/K ≤ 1-16*α)
    (hτ : 0 ≤ τ) (hδ : 0 < δ) (hc : 0 < c) (hsmall : τ + τ < δ*c)
    (hdiam : ∀ p ∈ S, ∀ x ∈ S, dist p x ≤ 1/2)
    (hvol : ∀ x ∈ S, ∀ s : ℝ, 0 < s → s ≤ 1 → c*s^n ≤ μ.real (ball x (α*s)))
    (hcost : ∀ p ∈ S, dyadicCost n μ E 1 p ≤ ENNReal.ofReal τ)
    (ht : ∀ p ∈ S, ∀ s : ℝ, 0 < s → ∀ᵐ y ∂μ.restrict (ball p s),
      s * (timeCost (fun z => ENNReal.ofReal (E z)) p y).toReal ≤ δ →
        |dist (f p) (f y) - dist p y| ≤ α*s) : BiLipOn K S f := by
  intro p hp x hx
  by_cases hpx : p = x
  · simp [hpx]
  obtain ⟨j,hj,hj'⟩ := dyadic_match (dist_pos.mpr hpx) (hdiam p hp x hx)
  let s := dyadicRadius 1 j
  have hs : 0 < s := dyadicRadius_pos zero_lt_one _
  have hs' : s ≤ 1 := dyadicRadius_le zero_le_one _
  have hαs : α*s ≤ 1/4*s := mul_le_mul_of_nonneg_right ha' hs.le
  have hpU : ball x (α*s) ⊆ ball p s :=
    ball_subset_ball' (by linarith only [hαs,hs,dist_comm p x,show 2*dist p x ≤ s from hj])
  have hxU : ball x (α*s) ⊆ ball x s := ball_subset_ball (by linarith)
  have he' (w : X) (hw : w ∈ S) : scaleCost n μ E s w ≤ ENNReal.ofReal τ :=
    (ENNReal.le_tsum (f := fun i => scaleCost n μ E (dyadicRadius 1 i) w) j).trans (hcost w hw)
  obtain ⟨y,hy,⟨hpy,hxy⟩,hp',hx'⟩ := scale_cost_pair he hs hτ hδ hc hsmall
    (he' p hp) (he' x hx) measurableSet_ball hpU hxU (hvol x hx s hs hs')
    ((ae_restrict_of_ae_restrict_of_subset hpU (ht p hp s hs)).and
      (ae_restrict_of_ae_restrict_of_subset hxU (ht x hx s hs)))
  exact chart_via_point (y := y) hK ha hu hl hj' (by rw [dist_comm]; exact (mem_ball.mp hy).le)
    (hpy hp') (hxy hx')

end CheegerColding
