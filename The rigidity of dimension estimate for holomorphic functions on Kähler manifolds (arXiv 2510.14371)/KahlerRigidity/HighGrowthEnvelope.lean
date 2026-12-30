import KahlerRigidity.HighGrowthDensity
import KahlerRigidity.Envelope

/-!
# A global strict viscosity weight from the growth threshold

The density vanishes precisely at the critical points of the chosen
projection. The upper envelope uses regular endpoints only, even at a
critical base point.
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


theorem high_growth_envelope
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (V : X → ℝ) (A : ℝ), Continuous V ∧
      (∀ x, V x ≤ A + ((4*n*(d-1)+2*d : ℕ) : ℝ) * Real.log (1 + dist p x)) ∧
        K.StrictViscosity V := by
  obtain ⟨u,C,hu,hn,hp,hg,hs,ht⟩ := K.high_growth_density ha hdim hc hd hb hsize
  exact K.exists_strict_envelope hc hd hb hu hn hp hg hs ht

end KahlerRigidity.Liu.ParallelComplexStructure
