import Applications.ProperCoordinates
import Applications.SectionFourPaper
import Applications.VolumeUniformization
import KahlerRigidity.AtlasDimension

/-!
# Second rigidity

The Section 4 compactness proof gives maximal volume growth. Apply
uniformization to the same manifold with the same Riemannian metric.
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
  {p : X}

/-- Theorem 1.9 of Chu, Deng, Hao and Li. The dimension hypothesis
alone, in the stated Kähler setting, implies biholomorphism with affine
space. No choice of volume measure is required from the caller. -/
theorem theorem_1_9 (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    BiholomorphicToSpace n X := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hdim := K.real_dimension_of_atlas ha p
  cases m with
  | zero =>
    have : n = 0 := by omega
    subst n
    let _ : Subsingleton X := point_of_dimension_zero (n := 0) rfl
    exact (not_compactSpace_iff.mpr (noncompact_of_threshold hsize) inferInstance).elim
  | succ m =>
    exact K.uniformization_of_maximal_volume_growth ha hdim hc hd hb
      (K.theorem_1_8_paper ha hc hd hb hsize)

end KahlerRigidity.Liu.ParallelComplexStructure
