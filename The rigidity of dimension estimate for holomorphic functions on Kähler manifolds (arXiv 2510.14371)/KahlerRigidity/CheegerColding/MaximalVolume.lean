import KahlerRigidity.CheegerColding.ComplexSupport
import KahlerRigidity.CheegerColding.Sampling
import KahlerRigidity.CheegerColding.SamplingVolume

/-!
# Maximal volume growth from the holomorphic dimension threshold

The fixed-radius proof uses the complex Hessian of squared distance,
a Gaussian maximum, polynomial amplification and sampling. It does
not assume or construct a Euclidean tangent of a limit at infinity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- At growth order d t², a mesh of size proportional to 1/t suffices
on any fixed ball. The constants do not depend on the radius. -/
theorem holomorphic_sampling
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (d : ℕ)
    (R : ℝ) (hR : 0 < R) (t : ℕ) (ht : 0 < t) (S : Finset X)
    (hnet : ∀ y ∈ closedBall p R, ∃ z ∈ S,
      dist y z ≤ R / ((8 * ((d : ℝ) + 1) * Real.exp 2) * (t : ℝ))) :
    Module.finrank ℂ (O n p (d*t^2)) ≤ S.card := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨hthree,hg⟩ := K.estimates ha hm hc hd hb
  refine sampling_bound (hthree p) hg ?_ d R hR t ht S hnet
  intro f hf q z a τ ha' ht' he hz hr hs
  obtain ⟨hsm,hl⟩ := K.smooth_and_linear ha hf
  obtain ⟨W,F,hW,hw,hF,hval,hmaj,htrace⟩ := K.squared_distance_support hb hc hd p z
  exact K.no_peak_contact hb hc hd hsm hl ha' ht' he hz hr hs hW hw hF hval hmaj htrace

/-- Theorem 1.8 for the intrinsic metric and Riemannian volume.
This proof requires no limit-space hypotheses. -/
theorem maximal_volume_growth
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n :=
  K.maximal_volume_of_sampling ha hm hdim hc hd hb
    (K.holomorphic_sampling ha hm hc hd hb p d) hsize

/-- Equivalent sharp upper bound for growth spaces in the collapsed case. -/
theorem collapsed_dimension
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : ¬ MaximalVolumeGrowth g.volumeMeasure n) (p : X) (d : ℕ) :
    Module.finrank ℂ (O n p d) ≤ N₃ n d :=
  le_of_not_gt fun h => hvol (K.maximal_volume_growth ha hm hdim hc hd hb h)

/-- Theorem 1.9 with just the separate uniformization theorem as input. -/
theorem second_rigidity_of_uniformization
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (uniformization : MaximalVolumeGrowth g.volumeMeasure n → BiholomorphicToSpace n X)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X := by
  have hg := K.maximal_volume_growth ha hm hdim hc hd hb hsize
  exact ⟨hg,uniformization hg⟩

end KahlerRigidity.Liu.ParallelComplexStructure
