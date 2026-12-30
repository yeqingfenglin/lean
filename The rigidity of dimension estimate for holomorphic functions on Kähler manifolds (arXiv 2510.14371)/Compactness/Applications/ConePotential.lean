import Applications.ConePotentialRestore
import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# Radial potentials from the dimension threshold

At every sufficiently large radius the potential solves the exact
Poisson equation on twice the ball and has a linear gradient bound.
The errors in its normalized value and average squared Hessian defect
can be made simultaneously as small as desired.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open _root_.CheegerColding.ConePotential

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Geometric construction using the asymptotic volume ratio. -/
theorem cone_potential_and_gradient_of_volume
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) (q : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop,
      ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u ∧
        (∀ x ∈ ball q (2*R), D.laplacian u x = (m:ℝ)+1) ∧
        (∀ x ∈ ball q (2*R), g.tangentNorm x (D.gradient u x) ≤ C*R) ∧
        (∀ x ∈ closedBall q R, |u x - (dist q x)^2/2| ≤ δ*R^2) ∧
        _root_.CheegerColding.MeanBound g.volumeMeasure (ball q R) (hessianError D u) δ ∧
        _root_.CheegerColding.MeanBound g.volumeMeasure (ball q R)
          (fun x => (g.tangentNorm x (D.gradient u x) - dist q x)^2) (R^2*δ) := by
  let M : _root_.CheegerColding.RicciModel m 0 X :=
    { g := g
      D := D
      complete := hc
      intrinsic := hd
      nonneg := le_rfl
      ricci := fun x v => by simpa using K.ricci_nonneg hb x v }
  have hv := (_root_.CheegerColding.BlowDown.maximalVolumeGrowth_iff M q hdim).mp hvol
  exact ⟨gradBound m,gradBound_pos m,fun _ hδ => eventually_radial M hm hv hδ⟩

/-- Radial estimates keeping only the Hessian error. -/
theorem cone_potential_of_volume
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) (q : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop,
      ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u ∧
        (∀ x ∈ ball q (2*R), D.laplacian u x = (m:ℝ)+1) ∧
        (∀ x ∈ ball q (2*R), g.tangentNorm x (D.gradient u x) ≤ C*R) ∧
        (∀ x ∈ closedBall q R, |u x - (dist q x)^2/2| ≤ δ*R^2) ∧
        _root_.CheegerColding.MeanBound g.volumeMeasure (ball q R) (hessianError D u) δ := by
  obtain ⟨C,hC,h⟩ := K.cone_potential_and_gradient_of_volume hm hdim hc hd hb hvol q
  refine ⟨C,hC,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with R hR
  obtain ⟨u,hu,hΔ,hg,hv,hH,-⟩ := hR
  exact ⟨u,hu,hΔ,hg,hv,hH⟩

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

/-- The growth dimension bound suffices at an arbitrary center. -/
theorem cone_potential
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop,
      ∃ u : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u ∧
        (∀ x ∈ ball q (2*R), D.laplacian u x = (m:ℝ)+1) ∧
        (∀ x ∈ ball q (2*R), g.tangentNorm x (D.gradient u x) ≤ C*R) ∧
        (∀ x ∈ closedBall q R, |u x - (dist q x)^2/2| ≤ δ*R^2) ∧
        _root_.CheegerColding.MeanBound g.volumeMeasure (ball q R) (hessianError D u) δ := by
  let _ := noncompact_of_threshold hsize
  exact K.cone_potential_of_volume hm hdim hc hd hb
    (K.maximal_volume_growth ha hm hdim hc hd hb hsize) q

end KahlerRigidity.Liu.ParallelComplexStructure
