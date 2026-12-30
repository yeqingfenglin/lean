import Applications.ConeEuler
import Applications.ConeVectorSolve
import Applications.VolumeJets
import KahlerRigidity.UniformEuler

/-!
# Uniformization under maximal volume growth

The geometric input is the lower bound for Riemannian ball volumes.
The scalar estimates construct a proper tuple, the weight and the
interpolating functions. The vector estimate supplies the local Euler
actions. The last step passes to a derivation and global coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [μ₀ : MeasurableSpace X] [b₀ : BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

open _root_.CheegerColding.ConePotential

/-- The maximal volume growth case of Kähler uniformization, used in
the passage from Theorem 1.8 to Theorem 1.9. -/
theorem uniformization_of_maximal_volume_growth
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n) :
    BiholomorphicToSpace n X := by
  let p := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨e,k,F,hF,hpr,_⟩ := K.proper_coordinates_of_volume ha hdim hc hd hb hvol p
  have hctrl := K.jet_control_of_volume ha hdim hc hd hb hvol hF hpr
  have hsolve := vector_solve K ha hdim hc hd hb
  have hEuler := K.local_euler_of_vector_solve ha (by omega) hdim hc hd hb hvol hsolve p
  exact K.uniformization_of_control_euler ha hdim hc hd hb hctrl hEuler ⟨e,k,F,hF,hpr⟩

end KahlerRigidity.Liu.ParallelComplexStructure
