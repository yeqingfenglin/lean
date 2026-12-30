import KahlerRigidity.ExtremalSplit
import KahlerRigidity.FirstRigidity

/-!
# First rigidity by the splitting argument of Section 3

Split the residual factor using the one-function equality theorem,
iterate on the universal cover, then use the invariant polynomial
count to descend. The independent curvature-contact proof is in
`KahlerRigidity.FirstRigidity`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity

universe u
variable {m n k d : ℕ}

namespace KahlerFactor

/-- Theorem 2.5 for a nonzero function of positive order. -/
theorem theorem_2_5 (Y : KahlerFactor.{u} n) (hn : 1 ≤ n) (h : Y.Extremal) :
    Nonempty (Split Y (n-1)) := by
  cases n with
  | zero => omega
  | succ r => exact Y.split_of_extremal h

/-- Theorem 3.1. The new decomposition uses the same remaining
factor as the splitting of the old one. -/
theorem Decomposition.theorem_3_1 {F : KahlerFactor.{u} n} (S : Decomposition F k)
    (hk : k < n) (hd : 1 ≤ d)
    (h : splitThreshold n k d + 1 ≤ Module.finrank ℂ (O n F.p d)) :
    ∃ T : Split S.Y (n-(k+1)), ∃ S' : Decomposition F (k+1), S'.Y = T.Z := by
  have hT := S.Y.theorem_2_5 (by omega) (S.residual_extremal hk hd h)
  rw [Nat.sub_sub] at hT
  obtain ⟨T⟩ := hT
  exact ⟨T,S.advance T,rfl⟩

/-- Corollary 3.2. All Euclidean directions split off. -/
theorem corollary_3_2 (F : KahlerFactor.{u} n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n F.p d)) : FlatAt n F.p := by
  have hi (k : ℕ) (hk : k ≤ n) : Nonempty (Decomposition F k) := by
    induction k with
    | zero => exact ⟨Decomposition.initial F⟩
    | succ k ih =>
      obtain ⟨S⟩ := ih (by omega)
      have hs := S.theorem_3_1 hk hpos
        ((Nat.add_le_add_right (threshold_le hk hpos) 1).trans hsize)
      exact ⟨hs.choose_spec.choose⟩
  exact (hi n le_rfl).elim Decomposition.flat

end KahlerFactor

namespace Liu.ParallelComplexStructure

variable {X : Type u} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {p : X}

variable (K : ParallelComplexStructure D)

/-- Theorem 1.6 via Theorem 3.1 and Corollary 3.2. -/
theorem theorem_1_6_by_splitting
    (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p := by
  have hdim := K.real_dimension_of_threshold ha hc hd hb hn hpos hsize
  subst m
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  obtain ⟨q,rfl⟩ := L.onto p
  let F : KahlerFactor.{u} n := {
    X := L.V
    p := q
    g := L.G
    D := L.connection
    K := L.structureJ
    compatible := L.compatible
    complete := L.complete
    intrinsic := L.intrinsic
    nonnegative := L.nonnegative hb }
  have hf : FlatAt n q :=
    F.corollary_3_2 hpos (hsize.trans (L.dimension_le hb hc hd q d))
  exact L.flat_cover hc hd hf hn hpos ((Nat.add_le_add_right (third_le_second hn hpos) 1).trans hsize)

end Liu.ParallelComplexStructure
end KahlerRigidity
