import Applications.ConeSolve
import Applications.ConeProper
import Applications.SectionFour

/-!
# Proper polynomial-growth maps under the dimension hypothesis

The local and global estimates have absolute constants. They give
separation on arbitrarily large shells, hence a finite family of
global functions with a linear joint lower bound outside a ball.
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
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}


open _root_.CheegerColding.ConePotential GrowthApproximation

theorem high_growth_scale_separation    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ e : ℕ, ScaleSeparation (holomorphicAlgebra n) p e := by
  exact scale_separation_of_solve K ha (by omega) hdim hc hd hb
    (K.theorem_1_8_section_four ha hdim hc hd hb hsize)
    (ball_solve K ha hdim hc hd hb) (global_solve K ha hdim hc hd hb) p

theorem high_growth_proper    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (e k : ℕ) (F : X → Fin k → ℂ), (∀ j, (fun x => F x j) ∈ O n p e) ∧
      IsProperMap F ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) := by
  exact proper_holomorphic_of_solve K ha (by omega) hdim hc hd hb
    (K.theorem_1_8_section_four ha hdim hc hd hb hsize)
    (ball_solve K ha hdim hc hd hb) (global_solve K ha hdim hc hd hb) p

end KahlerRigidity.Liu.ParallelComplexStructure
