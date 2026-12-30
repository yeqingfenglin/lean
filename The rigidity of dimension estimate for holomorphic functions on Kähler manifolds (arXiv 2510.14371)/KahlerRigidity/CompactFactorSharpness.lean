import KahlerRigidity.CompactFactorDistance
import KahlerRigidity.CompactFactorVolume
import KahlerRigidity.CheegerColding.MovingCenter

/-!
# Sharpness of the second threshold in the original geometric category

The projection contracts intrinsic distances and the Euclidean slices
are isometric. This suffices to compute the dimension and estimate the
Riemannian volume without a formula for distances between slices.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter Set Manifold MeasureTheory
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.CompactFactor.ProjectiveLine

open ExampleMetric ExampleMetric.ProductGeometry

variable {m n : ℕ} (c : RealModel n ≃L[ℝ] (Option (Fin m) → ℂ))

local notation "Z" => (Base m × OnePoint ℂ)

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

/-- Restricting to a horizontal slice fully recovers intrinsic growth. -/
theorem intrinsic_dimension (d : ℕ) (q : OnePoint ℂ) :
    letI := realAtlas c
    letI := realManifold c
    letI := coordinateAtlas m
    letI := (globalMetric c).toMetricSpace
    Module.finrank ℂ (O (m+1) ((0,q) : Z) d) = N₃ (m+1) d := by
  let _ := realAtlas c
  let _ := realManifold c
  let _ := coordinateAtlas m
  let _ := (globalMetric c).toMetricSpace
  let p : Base m := 0
  let A := holAlgebra 𝓘(ℂ, Base m) (Base m)
  let B := holAlgebra (productModel m) Z
  have hB : holomorphicAlgebra (m+1) (X := Z) = B :=
    SetLike.ext fun f => differentiable_rechart m f
  rw [O,hB]
  refine Eq.trans ?_ (euclidean_dimension m d)
  symm
  suffices Nonempty (growthSpace A p d ≃ₗ[ℂ] growthSpace B (p,q) d) from
    this.some.finrank_eq
  constructor
  have hπ (z : Z) : dist p z.1 ≤ dist (p, q) z := dist_base_le_intrinsic c (p,q) z
  have hh (f : Base m → ℂ) (hf : f ∈ A) : f ∘ Prod.fst ∈ B :=
    MDifferentiable.comp (show MDifferentiable 𝓘(ℂ, Base m) 𝓘(ℂ, ℂ) f from hf)
      mdifferentiable_fst
  apply LinearEquiv.ofBijective (pullbackMap A B Prod.fst p (p,q) d rfl hπ hh)
  refine ⟨pullback_injective A B Prod.fst p (p,q) d rfl hπ hh (fun x => ⟨(x,q), rfl⟩), ?_⟩
  intro f
  have hf : MDifferentiable (𝓘(ℂ, Base m).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) f.val := f.property.1
  have hr : (fun x => f.val (x,q)) ∈ A :=
    hf.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hg : HasGrowth p d (fun x => f.val (x,q)) :=
    ((mem_growthSpace.mp f.property).2).pullback («π» := fun x => (x,q)) rfl
      (fun x => (horizontal_isometry c p x q).le)
  refine ⟨⟨_, mem_growthSpace.mpr ⟨hr, hg⟩⟩, ?_⟩
  apply Subtype.ext
  funext z
  have hv : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => f.val (z.1,y)) :=
    hf.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  exact hv.apply_eq_of_compactSpace q z.2

/-- Section 1.2 and Remark 1.10. The very same smooth metric supplies
completeness, the distance in the definition of growth, curvature and
the volume of balls. This includes the compact case in dimension one. -/
theorem intrinsic_sharpness (m : ℕ) :
    let c := ProductGeometry.coordinates (Fin m)
    letI := realAtlas c
    letI := realManifold c
    letI := coordinateAtlas m
    let g := globalMetric c
    let K := globalStructure c
    letI := g.toMetricSpace
    IsManifold 𝓘(ℂ, Fin (m+1) → ℂ) ω (Base m × OnePoint ℂ) ∧ ConnectedSpace (Base m × OnePoint ℂ) ∧
      (0 < m → NoncompactSpace (Base m × OnePoint ℂ)) ∧
      K.AtlasCompatible (m+1) ∧ K.NonnegativeBisectional ∧ MetricComplete g ∧
      (∀ x y : (Base m × OnePoint ℂ), dist x y = (g.edist x y).toReal) ∧
      (∀ (p : (Base m × OnePoint ℂ)) (d : ℕ), Module.finrank ℂ (O (m+1) p d) = N₃ (m+1) d) ∧
      ¬ BiholomorphicToSpace (m+1) (Base m × OnePoint ℂ) ∧ ¬ MaximalVolumeGrowth g.volumeMeasure (m+1) := by
  let c := ProductGeometry.coordinates (Fin m)
  let _ := realAtlas c
  let _ := realManifold c
  let _ := coordinateAtlas m
  let _ := (globalMetric c).toMetricSpace
  obtain ⟨hm,hc,_,hn,_,hnb,_⟩ := coordinate_sharpness m
  refine ⟨hm,hc,hn,global_atlas_compatible c,global_nonnegative c,intrinsic_complete c,
    fun _ _ => rfl,?_,hnb,global_not_maximal_volume_growth_of_projection c
      (dist_base_le_intrinsic c)⟩
  intro p d
  rw [O, CheegerColding.growthSpace_center_eq _ p ((0,OnePoint.infty) : (Base m × OnePoint ℂ))]
  exact intrinsic_dimension c d _

end KahlerRigidity.CompactFactor.ProjectiveLine
