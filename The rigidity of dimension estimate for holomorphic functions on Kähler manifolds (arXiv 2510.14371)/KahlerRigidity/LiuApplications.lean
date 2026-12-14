import KahlerRigidity.LiuThreeCircle
import KahlerRigidity.LiuRatios
import KahlerRigidity.LiuRicci
import KahlerRigidity.ChengYauMetric
import KahlerRigidity.CheegerColding.LimitFamily
import KahlerRigidity.Collapsed

/-!
# The estimates in the dimension rigidity project

The two original analytic hypotheses, including their moving-center versions,
are proved from a single Riemannian metric and complex structure. The geometric
existence of a blow-down and the identification of its scalar limit equations
are separate issues.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter MeasureTheory
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- The two inputs of the moving-center compactness argument. -/
theorem estimates (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional) :
    (∀ p : X, ThreeCircle p (holomorphicAlgebra n)) ∧
    UniformGradient (holomorphicAlgebra n (X := X)) :=
  ⟨K.threeCircle ha hc hd (fun x u _ => K.sectional_nonneg hb x u),
   K.uniformGradient ha hm hc hd (K.ricci_nonneg hb)⟩

/-- The two original fixed-center hypotheses of the rigidity project. -/
theorem estimates_at (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (p : X) :
    ThreeCircle p (holomorphicAlgebra n) ∧ InteriorGradient p (holomorphicAlgebra n) := by
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact ⟨ht p,hg.interior p⟩

/-- Lemma 4.1 up to the identification of the equations on the limit space.
The centers may move. The functions use one subsequence and retain their
linear independence and their growth order. -/
theorem limit_family (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (B : BlowDown X (0 : E))
    (p : X) (d : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin (Module.finrank ℂ (O n p d)) → ℕ → X → ℂ)
        (F : Fin (Module.finrank ℂ (O n p d)) → E → ℂ),
        LinearIndependent ℂ F ∧ (∀ j i, f j i ∈ O n p d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (B.sample (φ i) z)) (F j) atTop) ∧
        (∀ j, Continuous (F j)) ∧ (∀ j x, ‖F j x‖ ≤ (2+‖x‖)^d) ∧
        (∀ j i y, dist (B.center (φ i)) y ≤ B.scale (φ i) → ‖f j i y‖ ≤ 1) := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact B.limit_family hg ht p d (fun _ hf => MDifferentiable.continuous hf)

/-- Fixed-center volume growth, retaining only the collapsed comparison
and limit-analysis alternative from the original formulation. -/
theorem volume_growth [MeasurableSpace X] {μ : Measure X}
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (p : X) (d : ℕ)
    (collapse : ¬MaximalVolumeGrowth μ n →
      ∃ L : Comparison p n, L.LimitAnalysis (holomorphicAlgebra n) d)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates_at ha hm hc hd hb p
  exact volume_growth_of_comparison ht hg (fun _ hf => MDifferentiable.continuous hf)
    collapse hdim

end KahlerRigidity.Liu.ParallelComplexStructure
