import Applications.RadialFrequencyUniform
import KahlerRigidity.GrowthExponentBasic

/-!
# Uniform Euler estimates for the polynomial growth decomposition

On a complete manifold with nonnegative bisectional curvature and
maximal volume growth, a single sharp radial potential works for every
summand and every element of that summand. The conclusion holds at all
sufficiently large scales.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open _root_.CheegerColding (MeanBound)
open _root_.CheegerColding.ConePotential (Sharp)
open _root_.CheegerColding.RadialFrequency
open GrowthApproximation

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {p : X} {ε : ℝ}

theorem sharp_radial_family_of_volume
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (s : Finset ℝ) (E : ℝ → Set (X → ℂ))
    (hα : ∀ α ∈ s, 0 ≤ α)
    (hhol : ∀ α ∈ s, ∀ f ∈ E α, MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f)
    (hsc : ∀ α ∈ s, ∀ t : ℝ, 0 < t → ∀ᶠ R : ℝ in atTop,
      ∀ f ∈ E α, maxModulus p f (t*R) ≤ 2 * t^α * maxModulus p f R)
    (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ u, Sharp K p R ε u ∧ ∀ α ∈ s, ∀ f ∈ E α,
      MeanBound g.volumeMeasure (ball p R)
        (fun x => ‖mvfderiv (𝓡 (m+1)) f x (D.gradient u x) - (α:ℂ)*f x‖^2)
        (ε * maxModulus p f R ^ 2) := by
  obtain ⟨V,hV⟩ := volume_control K hdim hc hd hb hvol p
  have he := OnLargeScale.finite s
    (P:=fun α R u => ∀ f ∈ E α, MeanBound g.volumeMeasure (ball p R)
      (eulerError D u f α) (ε * maxModulus p f R ^ 2))
    (fun α h => complex_large K ha hm hc hd hb hV (hα α h) hε (hhol α h) (hsc α h))
  exact OnLargeScale.obtain_potential hm hdim hc hd hb hvol
    ((sharp_at_scale (K:=K) hV hε).and he)

/-- The Euler estimate on all growth layers, using maximal volume growth. -/
theorem sharp_radial_homogeneity_of_volume
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (S : GrowthSplitting (holomorphicAlgebra n) p d) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ u, Sharp K p R ε u ∧ ∀ α ∈ S.degrees, ∀ f ∈ S.space α,
      MeanBound g.volumeMeasure (ball p R)
        (fun x => ‖mvfderiv (𝓡 (m+1)) f x (D.gradient u x) - (α:ℂ)*f x‖^2)
        (ε * maxModulus p f R ^ 2) := by
  exact K.sharp_radial_family_of_volume ha hm hdim hc hd hb hvol S.degrees
    (fun α => (S.space α : Set (X → ℂ))) S.nonneg
    (fun α hα _ hf => (mem_growthSpace.mp (S.le α hα hf)).1) S.uniform hε

/-- The dimension threshold implies the simultaneous radial estimates. -/
theorem sharp_radial_homogeneity
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (S : GrowthSplitting (holomorphicAlgebra n) p d) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ u, Sharp K p R ε u ∧ ∀ α ∈ S.degrees, ∀ f ∈ S.space α,
      MeanBound g.volumeMeasure (ball p R)
        (fun x => ‖mvfderiv (𝓡 (m+1)) f x (D.gradient u x) - (α:ℂ)*f x‖^2)
        (ε * maxModulus p f R ^ 2) := by
  let _ := noncompact_of_threshold hsize
  exact K.sharp_radial_homogeneity_of_volume ha hm hdim hc hd hb
    (K.maximal_volume_growth ha hm hdim hc hd hb hsize) S hε

end KahlerRigidity.Liu.ParallelComplexStructure
