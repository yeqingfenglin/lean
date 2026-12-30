import KahlerRigidity.HighGrowthEnvelope
import KahlerRigidity.RealInverse
import KahlerRigidity.LocalPSH
import KahlerRigidity.RichbergGlobal

/-!
# A global smooth strictly plurisubharmonic weight of logarithmic growth
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


theorem high_growth_strict_weight
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (W : X → ℝ) (A : ℝ), ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ W ∧
      (∀ x, W x ≤ A + ((4*n*(d-1)+2*d : ℕ) : ℝ) * Real.log (1 + dist p x)) ∧
      ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨V,A,hV,hg,ht⟩ := K.high_growth_envelope ha hdim hc hd hb hsize
  obtain ⟨W,hW,hbnd,hpos⟩ := Richberg.smooth_strict K
    (K.localSmoothable_of_strictViscosity ha (K.realInverseCharts ha hdim) hV ht)
  exact ⟨W,A+1,hW,fun x => by linarith only [hg x,(hbnd x).2],hpos⟩

end KahlerRigidity.Liu.ParallelComplexStructure
