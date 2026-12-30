import KahlerRigidity.CurveHolomorphic
import KahlerRigidity.FlatExponentialCover
import KahlerRigidity.RadialDescent

/-!
# First rigidity for complex curves at every positive integer order

For curves the dimension threshold forces zero curvature. The complete
exponential in a compatible frame is holomorphic. Pullback preserves the
growth order, and dimension equality yields the linear coordinate on
the manifold by radial descent.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {d : ℕ}

/-- Theorem 1.6 in dimension one, with no splitting assumption. -/
theorem theorem_1_6_curve
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : N₂ 1 d + 1 ≤ Module.finrank ℂ (O 1 p d)) :
    FlatAt 1 p := by
  obtain ⟨L,hL,h₀,_,hF,_⟩ := K.curve_holomorphic_exponential ha hc hd hb hpos hsize p
  obtain ⟨hu,hl⟩ := exponential_distances hc hd p L hL
  have he := linear_dimension_of_radial_curve h₀ hF hu hl hpos hsize
  exact K.linear_growth_isometry (m := 1) ha rfl hc hd hb he.ge

/-- Theorem 1.5 and the gap in dimension one. -/
theorem curve_dimension_gap
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d) (p : X) :
    Module.finrank ℂ (O 1 p d) ≤ N₁ 1 d ∧
    (Module.finrank ℂ (O 1 p d) = N₁ 1 d ↔ FlatAt 1 p) ∧
    (¬FlatAt 1 p → Module.finrank ℂ (O 1 p d) ≤ N₂ 1 d) := by
  have h := K.theorem_1_6_curve ha hc hd hb hpos (p := p)
  exact ⟨K.dimension_le_complete ha hc hd hb p d,
    ⟨fun he => h ((curve_threshold hpos).trans he.symm).le, fun hf => hf.dimension d⟩,
    fun hn => le_of_not_gt fun hgt => hn (h hgt)⟩

end KahlerRigidity.Liu.ParallelComplexStructure
