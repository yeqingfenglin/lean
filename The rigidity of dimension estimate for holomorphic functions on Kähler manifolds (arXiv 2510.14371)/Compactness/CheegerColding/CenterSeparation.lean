import CheegerColding.DyadicPair

/-!
# Separation from one good center

Use a nearby regular segment from the chosen center and the uniform
Lipschitz bound at the other endpoint. No cost bound there is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {n : ℕ}
  {p x : X} {f : X → Y} {E : X → ℝ} {L α τ δ c : ℝ}

theorem separation_of_cost (he : Continuous E) (hL : 0 ≤ L)
    (ha : 0 < α) (ha' : α ≤ 1/4) (hu : (2+L)*α ≤ 1/8)
    (hτ : 0 ≤ τ) (hδ : 0 < δ) (hc : 0 < c) (hsmall : τ + τ < δ*c)
    (hd : dist p x ≤ 1/2)
    (hvol : ∀ s : ℝ, 0 < s → s ≤ 1 → c*s^n ≤ μ.real (ball x (α*s)))
    (hcost : dyadicCost n μ E 1 p ≤ ENNReal.ofReal τ)
    (hl : ∀ y ∈ ball x 1, dist (f x) (f y) ≤ L * dist x y)
    (ht : ∀ s : ℝ, 0 < s → ∀ᵐ y ∂μ.restrict (ball p s),
      s * (timeCost (fun z => ENNReal.ofReal (E z)) p y).toReal ≤ δ →
        |dist (f p) (f y) - dist p y| ≤ α*s) :
    dist p x ≤ 2 * dist (f p) (f x) := by
  by_cases hpx : p = x
  · simp [hpx]
  obtain ⟨j,hj,hj'⟩ := dyadic_match (dist_pos.mpr hpx) hd
  let s := dyadicRadius 1 j
  have hs : 0 < s := dyadicRadius_pos zero_lt_one _
  have hs' : s ≤ 1 := dyadicRadius_le zero_le_one _
  have hαs : α*s ≤ 1/4*s := mul_le_mul_of_nonneg_right ha' hs.le
  have hpU : ball x (α*s) ⊆ ball p s :=
    ball_subset_ball' (by linarith only [hαs,hs,dist_comm p x,show 2*dist p x ≤ s from hj])
  have he' : scaleCost n μ E s p ≤ ENNReal.ofReal τ :=
    (ENNReal.le_tsum (f := fun i => scaleCost n μ E (dyadicRadius 1 i) p) j).trans hcost
  obtain ⟨y,hy,hpy,hp',_⟩ := scale_cost_pair he hs hτ hδ hc hsmall
    he' he' measurableSet_ball hpU hpU (hvol s hs hs')
    (ae_restrict_of_ae_restrict_of_subset hpU (ht s hs))
  have hy' : dist x y ≤ α*s := by rw [dist_comm]; exact (mem_ball.mp hy).le
  have hb := (hl y (ball_subset_ball (by linarith : α*s ≤ 1) hy)).trans
    (mul_le_mul_of_nonneg_left hy' hL)
  linarith only [dist_triangle_right p x y,dist_triangle (f p) (f x) (f y),hb,hy',
    (abs_le.mp (hpy hp')).1,mul_le_mul_of_nonneg_right hu hs.le,show s ≤ 4*dist p x from hj']

theorem separation_tolerance (hL : 0 ≤ L) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/4 ∧ (2+L)*α ≤ 1/8 := by
  refine ⟨min (1/4) (1/8/(2+L)),by positivity,min_le_left _ _,?_⟩
  exact (le_div_iff₀' (by positivity : 0 < 2+L)).mp (min_le_right _ _)

end CheegerColding