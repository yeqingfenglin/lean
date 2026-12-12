import KahlerRigidity.Second
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Complex

/-!
# Holomorphic functions on metric complex manifolds

The distance and the measure are given separately. The geometric imports
needed to deduce collapse and uniformization from curvature are not present.
-/

noncomputable section
namespace KahlerRigidity
open scoped Manifold
open MeasureTheory

section CompactFactor

variable {H K X Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [MetricSpace X] [MetricSpace Y]
  [ChartedSpace H X] [ChartedSpace K Y]

/-- The full holomorphic algebra for a model with corners I. -/
def holAlgebra {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (I : ModelWithCorners ℂ F H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X] :
    Subalgebra ℂ (X → ℂ) where
  carrier := {f | MDifferentiable I 𝓘(ℂ, ℂ) f}
  add_mem' hf hg := MDifferentiable.add hf hg
  mul_mem' hf hg := MDifferentiable.mul hf hg
  algebraMap_mem' _ := mdifferentiable_const

/-- The compact-factor argument used for sharpness in §1.2.
The product is equipped with the max metric. -/
def compactFactorEquiv (p : X) (q : Y) (d : ℕ) [CompactSpace Y] [PreconnectedSpace Y]
    [IsManifold 𝓘(ℂ, K) 1 Y] :
    growthSpace (holAlgebra 𝓘(ℂ, H) X) p d ≃ₗ[ℂ]
      growthSpace (holAlgebra (𝓘(ℂ, H).prod 𝓘(ℂ, K)) (X × Y)) (p,q) d := by
  let A := holAlgebra 𝓘(ℂ, H) X
  let B := holAlgebra (𝓘(ℂ, H).prod 𝓘(ℂ, K)) (X × Y)
  have hπ (z : X × Y) : dist p z.1 ≤ dist (p,q) z := le_max_left _ _
  have hh (f : X → ℂ) (hf : f ∈ A) : f ∘ Prod.fst ∈ B :=
    MDifferentiable.comp (show MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, ℂ) f from hf)
      mdifferentiable_fst
  apply LinearEquiv.ofBijective (pullbackMap A B Prod.fst p (p,q) d rfl hπ hh)
  refine ⟨pullback_injective A B Prod.fst p (p,q) d rfl hπ hh (fun x => ⟨(x,q), rfl⟩), ?_⟩
  intro f
  have hf : MDifferentiable (𝓘(ℂ, H).prod 𝓘(ℂ, K)) 𝓘(ℂ, ℂ) f.val := f.property.1
  have hr : (fun x => f.val (x,q)) ∈ A :=
    hf.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hg : HasGrowth p d (fun x => f.val (x,q)) := by
    exact ((mem_growthSpace.mp f.property).2).pullback (π := fun x => (x,q)) rfl
      (fun x => by simp [Prod.dist_eq])
  refine ⟨⟨_, mem_growthSpace.mpr ⟨hr, hg⟩⟩, ?_⟩
  apply Subtype.ext
  funext z
  have hv : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, ℂ) (fun y => f.val (z.1,y)) :=
    hf.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  obtain ⟨c,hc⟩ := hv.exists_eq_const_of_compactSpace
  exact (congrFun hc q).trans (congrFun hc z.2).symm

end CompactFactor

variable {X : Type*} [MetricSpace X] (n : ℕ) [ChartedSpace (Fin n → ℂ) X]

/-- The algebra of complex-differentiable functions in the given atlas. -/
def holomorphicAlgebra : Subalgebra ℂ (X → ℂ) := holAlgebra 𝓘(ℂ, Fin n → ℂ) X

/-- The holomorphic polynomial-growth space in Definition 1.4, for integral d. -/
def O (p : X) (d : ℕ) := growthSpace (holomorphicAlgebra n) p d

/-- Biholomorphic equivalence with complex coordinate space in both directions. -/
def BiholomorphicToSpace (X : Type*) [MetricSpace X] [ChartedSpace (Fin n → ℂ) X] :=
  ∃ e : X ≃ (Fin n → ℂ), MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm

variable [MeasurableSpace X] {p : X} {d : ℕ} {μ : Measure X}

/-- Theorems 1.8 and 1.9 on actual function spaces, relative to the collapsed
limit theorem and the Liu / Lee–Tam uniformization input. -/
theorem second_rigidity_of_limit_alternative
    (collapse : ¬MaximalVolumeGrowth μ n →
      Nonempty (LiuLimit (holomorphicAlgebra n) p n d))
    (uniformization : MaximalVolumeGrowth μ n → BiholomorphicToSpace n X)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n ∧ BiholomorphicToSpace n X := by
  have h := volume_growth_of_limit_alternative collapse hdim
  exact ⟨h, uniformization h⟩

end KahlerRigidity

