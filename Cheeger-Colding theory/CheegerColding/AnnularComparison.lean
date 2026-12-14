import CheegerColding.AnnularTest
import PoincareLib.Geometry.Riemannian.Distance.CompleteBalls

/-!
# Excess comparison on a closed annulus

A point of very small excess puts the maximum above the outer boundary.
The comparison at a possible interior maximum then forces the maximum
onto the smaller sphere. No regularity of either sphere is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

section
variable {n : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
  {g' : RiemannianMetric n Y}

theorem proper_of_complete (hc : MetricComplete g')
    (hd : ∀ x y, dist x y = (g'.edist x y).toReal) : ProperSpace Y := by
  constructor
  intro p r
  rcases le_or_gt 0 r with hr|hr
  · have he : Metric.closedBall p r = {y | g'.edist p y ≤ ENNReal.ofReal r} := by
      ext y
      rw [Metric.mem_closedBall, dist_comm, hd, Set.mem_ofPred_eq,
        ← ENNReal.ofReal_le_ofReal_iff hr, ENNReal.ofReal_toReal (g'.edist_ne_top p y)]
    rw [he]
    exact g'.isCompact_closedBall_of_metricComplete hc p r
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty

end

variable {j : ℕ} {k R B L c : ℝ} {p q x y : X}

/-- Comparison with a prescribed pole separation L throughout the ball.
The witness y may be an approximate midpoint. -/
theorem annular_comparison_of_trace
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hj : 0 < j) (hb : 0 < B)
    (hL : 0 < L) (hp : R + L ≤ dist p x) (hq : R + L ≤ dist q x)
    (htrace : ∀ t : ℝ, c < t → t < R →
      2*(m:ℝ)*(1/L + k) < deriv (radialProfile j R B) t * ((m:ℝ)/t + m*k) +
        deriv (deriv (radialProfile j R B)) t)
    (hsmall : 0 < c) (hy : dist x y < R)
    (hw : c < dist x y →
      radialProfile j R B R < radialProfile j R B (dist x y) - excess p q y) :
    excess p q x ≤ excess p q y + 2*c + 2*B*R^(j+2) / c^j := by
  have hR : 0 < R := dist_nonneg.trans_lt hy
  rcases le_or_gt (dist x y) c with hxy|hxy
  · exact (excess_le p q x y).trans ((add_le_add le_rfl (show 2*dist x y ≤ 2*c by linarith)).trans
      (le_add_of_nonneg_right (by positivity)))
  let _ : ProperSpace X := proper_of_complete hc hd
  let S := closedBall x R ∩ {z | c ≤ dist x z}
  let V := fun z => radialProfile j R B (dist x z) - excess p q z
  have hS : IsCompact S := (isCompact_closedBall x R).inter_right
    (isClosed_le continuous_const (continuous_const.dist continuous_id))
  have hcont : ContinuousOn V S := by
    exact (((radialProfile.smooth j R B).continuousOn.comp
      (continuous_const.dist continuous_id).continuousOn
      (fun z hz => hsmall.trans_le (show c ≤ dist x z from hz.2)))).sub (continuous_excess p q).continuousOn
  have hyS : y ∈ S := ⟨mem_closedBall.mpr ((dist_comm _ _).trans_le hy.le), hxy.le⟩
  obtain ⟨z,hz,hmz⟩ := hS.exists_isMaxOn ⟨y,hyS⟩ hcont
  have hbig : radialProfile j R B R < V z := (hw hxy).trans_le (hmz hyS)
  have hzR : dist x z < R := by
    refine lt_of_le_of_ne ((dist_comm _ _).trans_le (mem_closedBall.mp hz.1)) ?_
    intro he
    unfold V at hbig
    rw [he] at hbig
    exact (sub_le_self _ (excess_nonneg p q z)).not_gt hbig
  have hcz : dist x z = c := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hz.2
    have hd' : ContinuousAt (fun w => dist x w) z := continuousAt_const.dist continuousAt_id
    have hm' : IsLocalMax V z := by
      filter_upwards [hd'.eventually (lt_mem_nhds h), hd'.eventually (gt_mem_nhds hzR)]
        with w hwc hwR
      exact hmz ⟨mem_closedBall.mpr ((dist_comm _ _).trans_le hwR.le), hwc.le⟩
    have hp' : L ≤ dist p z := by linarith [dist_triangle p z x, dist_comm z x]
    have hq' : L ≤ dist q z := by linarith [dist_triangle q z x, dist_comm z x]
    have htest := annular_contact D hm hc hd hk hRic hj hb
      (dist_pos.mp (hL.trans_le hp')) (dist_pos.mp (hL.trans_le hq')) (hsmall.trans h) hzR hm'
    have hbound (t : ℝ) (ht : L ≤ t) : (m:ℝ)/t + m*k ≤ m*(1/L + k) := by
      have h₁ := one_div_le_one_div_of_le hL ht
      rw [show (m:ℝ)/t + m*k = m * (1/t + k) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁]) (Nat.cast_nonneg m)
    linarith only [htest,hbound _ hp',hbound _ hq',htrace _ h hzR]
  unfold V radialProfile at hbig
  rw [hcz] at hbig
  have hle := excess_le p q x z
  rw [hcz] at hle
  have hquad : B*c^2 ≤ B*R^2 := by have := hxy.trans hy; gcongr
  linarith only [hbig, hle, excess_nonneg p q y, hquad,
    show 0 ≤ 2*B*R^(j+2)/R^j by positivity]

/-- Comparison with a prescribed pole separation L throughout the ball.
The witness y may be an approximate midpoint. -/
theorem annular_comparison
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hj : 0 < j) (hb : 0 < B) (hdim : (m:ℝ) + m*k*R ≤ (j:ℝ)+1)
    (hL : 0 < L) (hp : R + L ≤ dist p x) (hq : R + L ≤ dist q x)
    (hB : 1/L + k ≤ B)
    (hsmall : 0 < c) (hy : dist x y < R)
    (hw : c < dist x y →
      radialProfile j R B R < radialProfile j R B (dist x y) - excess p q y) :
    excess p q x ≤ excess p q y + 2*c + 2*B*R^(j+2) / c^j := by
  refine annular_comparison_of_trace D hm hc hd hk hRic hj hb hL hp hq ?_ hsmall hy hw
  intro t ht hr
  refine lt_of_lt_of_le ?_ (radialProfile.trace hj hb (hsmall.trans ht) hr hk hdim)
  linarith only [hb, mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) m)]

end CheegerColding
