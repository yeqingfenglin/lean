import KahlerRigidity.AtlasDimension
import KahlerRigidity.PaperDeckRigidityCover
import KahlerRigidity.PaperSplitting

/-!
# The proof of Theorem 1.6 through Sections 2 and 3

The dimension estimate passes to the universal cover. Corollary 3.2
identifies the cover with Euclidean space. The invariant function space
then has sufficient rank for the translation proof of Theorem 3.3.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

universe u
variable {m n d : ℕ} {X : Type u} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {p : X}
  (K : ParallelComplexStructure D)

/-- Theorem 1.6 via Corollary 3.2 and the translation argument of Theorem 3.3. -/
theorem theorem_1_6_paper
    (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p := by
  have hdim := K.real_dimension_of_atlas ha p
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
  apply L.theorem_3_3_by_translation hc hd hf hpos
  have he : (n+d).choose d = (n+d-1).choose (d-1) + (n+d-1).choose d := by
    simpa only [Nat.sub_add_cancel hpos,show n+d-1+1=n+d by omega]
      using Nat.choose_succ_succ' (n+d-1) (d-1)
  have h := (Nat.add_le_add_right (third_le_second hn hpos) 1).trans hsize
  rw [N₃,show n-1+d=n+d-1 by omega] at h
  omega

end KahlerRigidity.Liu.ParallelComplexStructure
