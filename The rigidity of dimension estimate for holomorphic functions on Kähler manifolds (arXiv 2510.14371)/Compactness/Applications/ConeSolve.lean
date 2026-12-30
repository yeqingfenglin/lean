import Applications.ConeShellBasic
import Applications.ConeProperBasic
import KahlerRigidity.DomainBall

/-!
# Weighted holomorphic approximation on the cone scales

Both estimates are consequences of the scalar weighted theory. The
local one uses the approximately quadratic potential on the ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)


  [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

open KahlerRigidity.CheegerColding

theorem ball_solve (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) : BallSolve K n := by
  let _ := proper_of_complete hc hd
  refine ⟨20^4*2, by norm_num, fun q R u hR hu c d φ hC hD hφ hpsh =>
    K.ball_weighted_estimate ha hdim hb hR hu.smooth hu.value ?_ hC hD hφ hpsh⟩
  intro x hx v
  have hv : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (g.pos x v hv).le
  exact (le_mul_of_one_le_left hv (by norm_num : (1:ℝ) ≤ 2-1/1000)).trans (hu.levi x hx v)

theorem global_solve (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) : GlobalSolve K n := by
  let _ := proper_of_complete hc hd
  exact ⟨2, by norm_num, fun R hR χ φ hχ cχ hφ ht hl =>
    K.global_weighted_estimate ha hdim hc hb hR hχ cχ hφ ht hl⟩

end CheegerColding.ConePotential
