import CheegerColding.SmallExcess
import CheegerColding.PointedLimit
import CheegerColding.BusemannLine
import CheegerColding.BusemannUniform

/-!
# Lines in pointed limits of manifolds with almost nonnegative Ricci curvature

The sources may vary and collapse. The limit arguments below use
only the finite-scale excess theorem, local metric approximation
and compactness of bounded closed subsets of the limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

/-- A source of real dimension m+1. Only smooth geometric data are supplied. -/
structure RicciModel (m : ℕ) (k : ℝ) (X : Type*) [MetricSpace X] where
  [connected : ConnectedSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
  [smooth : IsManifold (𝓡 (m+1)) ∞ X]
  g : RiemannianMetric (m+1) X
  D : LeviCivitaData g
  complete : MetricComplete g
  intrinsic : ∀ x y, dist x y = (g.edist x y).toReal
  nonneg : 0 ≤ k
  ricci : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v

variable {m : ℕ}

theorem RicciModel.hasSegments {k : ℝ} {X : Type*} [MetricSpace X]
    (M : RicciModel m k X) : HasSegments X := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  intro p q
  obtain ⟨_,_,γ,_,h₀,h₁,hγ⟩ := M.g.exists_minimizing_geodesic_of_metricComplete M.complete p q
  refine ⟨γ,h₀,h₁,fun s hs t ht => ?_⟩
  rw [M.intrinsic,hγ s hs t ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    Real.dist_eq,M.intrinsic]

namespace PointedLimit

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p) {k : ℕ → ℝ}

theorem excess_tendsto (a b x : Y) :
    Tendsto (fun i => excess (L.sample i a) (L.sample i b) (L.sample i x))
      atTop (𝓝 (excess a b x)) :=
  ((L.dist_tendsto a x).add (L.dist_tendsto b x)).sub (L.dist_tendsto a b)

include L

/-- Uniform small excess on a fixed ball in the limit. The witnesses a
and b only need to have sufficiently small excess at c. -/
theorem limit_small_excess (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ a b c : Y, T < dist a c → T < dist b c →
      excess a b c < δ → ∀ y ∈ closedBall c R, excess a b y < ε := by
  obtain ⟨δ,T,hδ,hT,H⟩ := small_excess m hm (2*R) (ε/2) (by positivity) (half_pos he)
  refine ⟨δ,T,hδ,hT,fun a b c ha hb hc y hy => ?_⟩
  have hy' : dist y c < 2*R := by linarith [mem_closedBall.mp hy]
  refine lt_of_le_of_lt (le_of_tendsto (L.excess_tendsto a b y) ?_) (half_lt_self he)
  filter_upwards [hk.eventually (gt_mem_nhds hδ),
    (L.dist_tendsto a c).eventually (lt_mem_nhds ha),
    (L.dist_tendsto b c).eventually (lt_mem_nhds hb),
    (L.excess_tendsto a b c).eventually (gt_mem_nhds hc),
    (L.dist_tendsto y c).eventually (gt_mem_nhds hy')] with i hki hai hbi hci hyi
  let _ := (M i).connected
  let _ := (M i).charts
  let _ := (M i).smooth
  exact (H (M i).D (M i).complete (M i).intrinsic (M i).nonneg hki.le (M i).ricci
    hai.le hbi.le hci _ (mem_closedBall.mpr hyi.le)).le

/-- The two Busemann functions of an isometric line are opposite. -/
theorem opposite_busemann (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {γ : ℝ → Y} (hγ : Isometry γ) (y : Y) :
    busemann γ y + busemann (reverseLine γ) y = 0 := by
  apply busemann_sum_zero hγ
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,T,hδ,hT,H⟩ := L.limit_small_excess hm M hk
    (show 0 < dist y (γ 0)+1 by positivity) he
  filter_upwards [eventually_gt_atTop T] with t ht
  have hpos := hT.trans ht
  have ha : dist (γ t) (γ 0) = t := by rw [hγ.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hpos]
  have hb : dist (γ (-t)) (γ 0) = t := by rw [hγ.dist_eq,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hpos]
  have hab : dist (γ t) (γ (-t)) = 2*t := by
    rw [hγ.dist_eq,Real.dist_eq,abs_of_pos (by linarith : 0 < t - -t)]
    ring
  have hzero : excess (γ t) (γ (-t)) (γ 0) < δ := by
    rw [excess,ha,hb,hab]; linarith
  have h := H _ _ _ (ht.trans_eq ha.symm) (ht.trans_eq hb.symm) hzero y
    (mem_closedBall.mpr (by linarith))
  have hn := excess_nonneg (γ t) (γ (-t)) y
  rw [excess,hab,dist_comm _ y,dist_comm (γ (-t)) y] at h hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact h

/-- Every point lies on a complete unit-speed geodesic with affine height.
This is a consequence of the Ricci hypothesis even for collapsed limits. -/
theorem line_through [ProperSpace Y] (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {γ : ℝ → Y} (hγ : Isometry γ) (x : Y) :
    ∃ c : ℝ → Y, Isometry c ∧ c 0 = x ∧ ∀ t, busemann γ (c t) = busemann γ x + t :=
  calibrated_line (L.hasSegments fun i => (M i).hasSegments) hγ
    (L.opposite_busemann hm M hk hγ) x

end PointedLimit
end CheegerColding
