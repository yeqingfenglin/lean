import KahlerRigidity.MaximalCurvature
import KahlerRigidity.FlatHolomorphic
import KahlerRigidity.FlatDescent

/-!
# Theorem 1.5 for arbitrary integral growth order

Equality in the jet bound implies zero curvature. The exponential is
holomorphic in a compatible frame, and minimal lifts allow descent of
linear growth functions. Apply linear rigidity at the chosen point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff

namespace KahlerRigidity

private theorem zero_flat {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    [ChartedSpace (Fin 0 → ℂ) Y] (p : Y) : FlatAt 0 p := by
  let _ : Subsingleton Y := point_of_dimension_zero (n := 0) rfl
  let e : EuclideanSpace ℂ (Fin 0) ≃ Y :=
    ⟨fun _ => p,fun _ => 0,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  have he : Isometry e := fun x y => by rw [Subsingleton.elim x y]; simp
  exact ⟨⟨e,he⟩,rfl,mdifferentiable_const,mdifferentiable_const⟩

namespace Liu.ParallelComplexStructure

variable {m n d : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
  {g : RiemannianMetric m Y} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : Y}

/-- Rigidity of the equality case without a splitting assumption. -/
theorem flat_of_maximal_dimension
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d) :
    FlatAt n p := by
  cases m with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact zero_flat p
  | succ k =>
    have hz := K.curvature_zero_of_maximal ha hdim hc hd hb (by omega) hpos hsize
    obtain ⟨L,hL,h₀,hF⟩ := K.flat_holomorphic_exponential ha hdim hc hz p
    exact K.flat_of_holomorphic_exponential ha hdim hc hd hb hpos hsize L hL h₀ hF

/-- Theorem 1.5, including both directions of the equality case. -/
theorem theorem_1_5
    (ha : K.AtlasCompatible n) (hdim : m = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d) (p : Y) :
    Module.finrank ℂ (O n p d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n p d) = N₁ n d ↔ FlatAt n p) :=
  ⟨K.dimension_le_complete ha hc hd hb p d,
    K.flat_of_maximal_dimension ha hdim hc hd hb hpos,fun h => h.dimension d⟩

end Liu.ParallelComplexStructure
end KahlerRigidity
