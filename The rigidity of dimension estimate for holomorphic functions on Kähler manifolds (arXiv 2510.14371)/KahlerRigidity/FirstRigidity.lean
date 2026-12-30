import KahlerRigidity.ContactPower
import KahlerRigidity.FlatCovering

/-!
# Theorem 1.6 and the sharp dimension gap

The jet count in Section 3 produces a sharp extremal for each proper
space of directions. A contact-set argument replaces the cited global
splitting theorem. It makes each limiting extremal direction null for
all bisectional pairings, so the curvature tensor vanishes. Section 3.3
then excludes a nontrivial flat quotient by counting invariant polynomials.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- No splitting or uniformization hypothesis is needed at the first
rigidity threshold. -/
theorem curvature_zero_of_threshold
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∀ x a b c e, D.curvatureTensor x a b c e = 0 :=
  K.curvature_zero_of_contact ha hc hd hb hn hpos hsize (K.contact_radius ha hc hd hb hpos)

/-- Theorem 1.6. In positive complex dimension, crossing the second
bound forces a pointed biholomorphic isometry with complex Euclidean space.
The real dimension is recovered from the same hypotheses. -/
theorem theorem_1_6
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p :=
  K.flat_at_of_zero_curvature ha
    (K.real_dimension_of_threshold ha hc hd hb hn hpos hsize) hc hd
    (K.curvature_zero_of_threshold ha hc hd hb hn hpos hsize) hn hpos hsize

/-- Theorems 1.5 and 1.6 together, including the full upper bound on
any manifold that is not biholomorphically isometric to Euclidean space. -/
theorem dimension_gap
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d) (p : X) :
    Module.finrank ℂ (O n p d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n p d) = N₁ n d ↔ FlatAt n p) ∧
    (¬FlatAt n p → Module.finrank ℂ (O n p d) ≤ N₂ n d) := by
  have hf := fun h => (K.theorem_1_6 ha hc hd hb hn hpos (p := p) h).2
  have hlt := second_lt_first hn hpos
  exact ⟨K.dimension_le_complete ha hc hd hb p d,
    ⟨fun h => hf (by omega), fun h => h.dimension d⟩,
    fun h => le_of_not_gt (fun hh => h (hf hh))⟩

end KahlerRigidity.Liu.ParallelComplexStructure
