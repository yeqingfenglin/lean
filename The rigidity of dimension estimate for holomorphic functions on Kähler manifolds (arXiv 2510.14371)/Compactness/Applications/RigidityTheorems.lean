import Applications.SecondRigidity
import KahlerRigidity.PaperDeckRigidity
import KahlerRigidity.MaximalRigidity

/-!
# The sharp thresholds in one statement

All three bounds use the same manifold, base point, growth space and
metric. The real dimension follows from the forward chart hypothesis.
The first rigidity proof uses the splitting and deck transformation
arguments. The second uses measured compactness and uniformization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

private theorem singleton_rigidity
    {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    [ChartedSpace (Fin 0 → ℂ) Y] (p : Y) :
    SimplyConnectedSpace Y ∧ FlatAt 0 p := by
  let _ : Subsingleton Y := point_of_dimension_zero (n := 0) rfl
  let E : EuclideanSpace ℂ (Fin 0) ≃ᵢ Y :=
    { toFun := fun _ => p
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      isometry_toFun := fun x y => by rw [Subsingleton.elim x y,edist_self,edist_self] }
  let _ : ContractibleSpace Y := E.toHomeomorph.symm.contractibleSpace
  exact ⟨inferInstance,E,rfl,mdifferentiable_const,mdifferentiable_const⟩

theorem rigidity_theorems [MeasurableSpace X] [BorelSpace X]
    (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d) (p : X) :
    Module.finrank ℂ (O n p d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n p d) = N₁ n d ↔ FlatAt n p) ∧
    (N₂ n d + 1 ≤ Module.finrank ℂ (O n p d) → SimplyConnectedSpace X ∧ FlatAt n p) ∧
    (N₃ n d + 1 ≤ Module.finrank ℂ (O n p d) →
      MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X) := by
  have hdim := K.real_dimension_of_atlas ha p
  obtain ⟨hbound,heq⟩ := K.theorem_1_5 ha hdim hc hd hb hpos p
  refine ⟨hbound,heq,fun hsize => ?_,fun hsize =>
    ⟨K.theorem_1_8_paper ha hc hd hb hsize,K.theorem_1_9 ha hc hd hb hsize⟩⟩
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    exact singleton_rigidity p
  exact K.theorem_1_6_paper ha hc hd hb hn hpos hsize

end KahlerRigidity.Liu.ParallelComplexStructure
