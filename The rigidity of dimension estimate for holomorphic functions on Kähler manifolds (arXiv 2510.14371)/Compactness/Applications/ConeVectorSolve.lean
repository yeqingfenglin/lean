import Applications.ConeVectorBasic
import KahlerRigidity.VectorClosed
import KahlerRigidity.VectorEstimate
import KahlerRigidity.VectorHolomorphic

/-!
# Holomorphic tangent-field approximation on the cone scales

The weighted error bound, the vanishing of the distributional
antiholomorphic derivative and the action on holomorphic functions
are all obtained from the geometric assumptions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ConnectedSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

open KahlerRigidity.CheegerColding
open VectorWeight

theorem vector_solve (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) : VectorSolve K n := by
  let _ := proper_of_complete hc hd
  obtain ⟨B⟩ := exists_measurableFrame g
  intro q r hr θ hθ ht hl A hA hs
  obtain ⟨V,hV,hw,hi,he⟩ := weak_tangent_estimate K B hb q r hr θ hθ ht hl A hA hs
  have hhol := weak_holomorphic K B (Nat.succ_pos _) hc hθ hV hw
  obtain ⟨L,hL,hae,hx⟩ := holomorphic_operator K ha hdim B hθ hV hhol
  exact ⟨L,V,hL,hae,hx,hi,he⟩

end CheegerColding.ConePotential
