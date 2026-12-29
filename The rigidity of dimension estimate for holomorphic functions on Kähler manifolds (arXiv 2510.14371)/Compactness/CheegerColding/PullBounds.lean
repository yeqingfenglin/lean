import CheegerColding.BorelInverse

/-!
# Metric control of the return maps on bounded balls

The balls may be centered at arbitrary fixed samples. All estimates
are uniform inside the ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.PointedLimit.BorelInverse

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p}

variable (A : L.BorelInverse) (z : Y) {R ε : ℝ}

include A
omit [BorelSpace Y] in
theorem pull_bounds (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ closedBall (L.sample i z) R,
      x ∈ closedBall (p i) (A.radius i) ∧ dist (A.pull i x) z ≤ R + ε ∧
        ∀ y ∈ closedBall (L.sample i z) R,
          |dist (A.pull i x) (A.pull i y) - dist x y| ≤ ε := by
  let D := R + dist z o + 1
  let e := min (ε/2) 1
  have he : 0 < e := lt_min (half_pos hε) zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have he₂ : e ≤ ε/2 := min_le_left _ _
  have hD : 0 < D := by unfold D; positivity
  have hz : z ∈ closedBall o D := mem_closedBall.mpr (by unfold D; linarith)
  have ht : Tendsto (fun i => dist (L.sample i z) (p i)) atTop (𝓝 (dist z o)) := by
    simpa only [L.base] using L.dist_tendsto z o
  filter_upwards [A.grows.eventually (eventually_ge_atTop D),A.tracks D hD e he,
    ht.eventually (gt_mem_nhds (lt_add_one _))] with i hi ht hdist
  have hm (x : X i) (hx : x ∈ closedBall (L.sample i z) R) :
      x ∈ closedBall (p i) (A.radius i) ∧ dist (A.pull i x) z ≤ R + e := by
    have hxp : x ∈ closedBall (p i) (A.radius i) := by
      apply mem_closedBall.mpr
      apply le_trans _ hi
      unfold D
      linarith only [mem_closedBall.mp hx,dist_triangle x (L.sample i z) (p i),hdist]
    exact ⟨hxp,by linarith only [(abs_le.mp (ht x hxp z hz)).2,mem_closedBall.mp hx]⟩
  intro x hx
  obtain ⟨hxp,hxz⟩ := hm x hx
  refine ⟨hxp,by linarith only [hxz,he₂,hε],?_⟩
  intro y hy
  obtain ⟨hyp,hyz⟩ := hm y hy
  have hy' : A.pull i y ∈ closedBall o D := by
    apply mem_closedBall.mpr
    unfold D
    linarith only [hyz,he₁,dist_triangle (A.pull i y) z o]
  have hyy := ht y hyp _ hy'
  rw [dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg] at hyy
  apply (abs_sub_le _ (dist x (L.sample i (A.pull i y))) _).trans
  have hxy := abs_dist_sub_le (L.sample i (A.pull i y)) y x
  rw [dist_comm _ x,dist_comm y x,dist_comm (L.sample i (A.pull i y)) y] at hxy
  exact (add_le_add (ht x hxp _ hy') (hxy.trans hyy)).trans (by linarith)

end CheegerColding.PointedLimit.BorelInverse
