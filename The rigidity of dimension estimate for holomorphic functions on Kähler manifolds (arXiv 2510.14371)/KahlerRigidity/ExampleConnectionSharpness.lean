import KahlerRigidity.ExampleConnectionAtlas

/-!
# Proposition 5.1 in the geometric class of the rigidity theorem

The first complex line carries the radial conformal factor and all
other factors are flat. The two curvature conventions and the dimension
statement below use a single metric and the same compatible atlas.
The final existence theorem makes the sharpness assertion without a
separate assumption about the existence of the metric or its connection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.ExampleMetric.ProductGeometry

variable {n : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) (lam : ℝ)

/-- The space is biholomorphic to complex coordinate space for all
parameters. This conclusion uses only its global chart. -/
theorem biholomorphic :
    letI := (metric e lam).toMetricSpace
    letI := complexAtlas e
    BiholomorphicToSpace (Fintype.card σ + 1) (RealModel n) := by
  have h := chart_forward e
  have h' := chart_inverse e
  let _ := (metric e lam).toMetricSpace
  let _ := complexAtlas e
  exact ⟨e.toEquiv.trans (reindex σ).toEquiv,
    (mdifferentiable_iff_differentiable.mpr (reindex σ).differentiable).comp h,
    h'.comp (mdifferentiable_iff_differentiable.mpr (reindex σ).symm.differentiable)⟩

/-- The first line has strictly positive holomorphic sectional
numerator at every point, so the actual curvature tensor never vanishes. -/
theorem positive_direction (D : LeviCivitaData (metric e lam)) (hu : lam < 1)
    (x : RealModel n) :
    ∃ u : RealModel n, 0 < D.curvatureTensor x u (rotation e u) u (rotation e u) := by
  refine ⟨firstLine e 1,?_⟩
  rw [bisectional_eq,productBisectional_eq,firstLine_none,norm_one,one_pow,mul_one,mul_one]
  exact mul_pos (by norm_num) (lineCurvature_pos hu _ _)

/-- Both parts of Proposition 5.1. The equality of bisectional
numerators accounts for the normalization of the real four-tensor. -/
theorem proposition_5_1 (σ : Type*) [Fintype σ] {d : ℕ}
    (hd : 1 ≤ d) (hl : ((d : ℝ)-1)/d < lam) (hu : lam < 1) :
    let r := 2 * (Fintype.card σ + 1)
    let c := coordinates σ
    let g := metric c lam
    let D := connection c lam
    let K := complexStructure c lam D
    letI := g.toMetricSpace
    letI := complexAtlas c
    ConnectedSpace (RealModel r) ∧ NoncompactSpace (RealModel r) ∧
    IsManifold 𝓘(ℂ, Fin (Fintype.card σ + 1) → ℂ) ∞ (RealModel r) ∧
    K.AtlasCompatible (Fintype.card σ + 1) ∧ MetricComplete g ∧
    (∀ x y, @dist (RealModel r) g.toMetricSpace.toDist x y = (g.edist x y).toReal) ∧
    K.NonnegativeBisectional ∧
    (∀ x u v : RealModel r, D.curvatureTensor x u (K.J x u) v (K.J x v) =
      2 * productBisectional (productCoefficients lam) (c x) (c u) (c v)) ∧
    (∀ x : RealModel r, ∃ u, 0 < D.curvatureTensor x u (K.J x u) u (K.J x u)) ∧
    BiholomorphicToSpace (Fintype.card σ + 1) (RealModel r) ∧
    ∀ p : RealModel r,
      Module.finrank ℂ (O (Fintype.card σ + 1) p d) = N₂ (Fintype.card σ + 1) d ∧
      ¬FlatAt (Fintype.card σ + 1) p := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  let _ : Fact (0 < lam) := ⟨(div_nonneg (sub_nonneg.mpr hd') (Nat.cast_nonneg _)).trans_lt hl⟩
  let _ : Fact (lam < 1) := ⟨hu⟩
  let c := coordinates σ
  have hconn : ConnectedSpace (RealModel (2 * (Fintype.card σ + 1))) := inferInstance
  have hnc := (splitCoordinates c).toHomeomorph.symm.isClosedEmbedding.noncompactSpace
  exact ⟨hconn,hnc,complex_manifold c ∞,atlas_compatible c lam _,metric_complete c lam,
    (metric c lam).toMetricSpace_dist,example_nonnegative lam σ hu,
    bisectional_eq c lam _,positive_direction c lam _ hu,biholomorphic c lam,sharp_at_every_point c lam hd hl hu⟩

/-- The sharp second dimension in an arbitrary positive complex
dimension. All geometry, including the connection, is supplied by the
example. The basepoint can be chosen after the metric. -/
theorem sharpness {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X) (_ : NoncompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2*m))) X) (_ : IsManifold (𝓡 (2*m)) ∞ X)
      (_ : ChartedSpace (Fin m → ℂ) X) (_ : IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ X)
      (g : RiemannianMetric (2*m) X) (D : LeviCivitaData g) (K : Liu.ParallelComplexStructure D),
      K.AtlasCompatible m ∧ MetricComplete g ∧ (∀ x y, dist x y = (g.edist x y).toReal) ∧
        K.NonnegativeBisectional ∧
        (∀ x : X, ∃ u, 0 < D.curvatureTensor x u (K.J x u) u (K.J x u)) ∧
        BiholomorphicToSpace m X ∧
        ∀ p : X, Module.finrank ℂ (O m p d) = N₂ m d ∧ ¬FlatAt m p := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h : ((d : ℝ)-1)/d < 1 := by rw [div_lt_iff₀ hd']; linarith
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let c := coordinates (Fin k)
  obtain ⟨hc,hn,hi,hK,hg,he,hb,_,hpos,hhol,hsharp⟩ := proposition_5_1 a (Fin k) hd ha ha'
  have hcard : Fintype.card (Fin k) + 1 = k.succ := by rw [Fintype.card_fin]
  rw [← hcard]
  exact ⟨RealModel (2 * (Fintype.card (Fin k) + 1)), (metric c a).toMetricSpace,
    hc,hn,inferInstance,inferInstance,complexAtlas c,hi,metric c a,connection c a,
    complexStructure c a (connection c a),hK,hg,he,hb,hpos,hhol,hsharp⟩

end KahlerRigidity.ExampleMetric.ProductGeometry
