import RigidityCompactness

/-! Interface tests for the application and the geometric input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding
open _root_.CheegerColding.KahlerBridge
open _root_.CheegerColding.BlowDown (NormalizedLimit EuclideanDiagonal unitVolume)

variable {m n d j : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/- The geometric input has no assumption on holomorphic dimension.
The displayed limit is independent of growth order and can be used
at every positive radius, with moving centers and radii. -/
omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
example
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ j < 2*n, ∃ B : BlowDown X (0 : Flat j), Collapsing B g.volumeMeasure n ∧
      B.WeakVolume g.volumeMeasure B.coordinates ∧
      ∀ z : Flat j, ∀ R : ℝ, 0 < R → ∀ q : ℕ → X,
        Tendsto (fun i => dist (q i) (B.sample i z) / B.scale i) atTop (𝓝 0) →
        ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 R) →
        Tendsto (fun i => g.volumeMeasure.real (ball (q i) (B.scale i * s i)) /
          g.volumeMeasure.real (ball (B.center i) (B.scale i))) atTop (𝓝 (R^j)) := by
  obtain ⟨k,hk,B,hc',H,hw⟩ := K.collapsed_measured_limit hdim hc hd hb p hneg
  refine ⟨k,hk,B,hc',hw,fun z R hR q hq s hs => ?_⟩
  rw [← _root_.CheegerColding.BlowDown.unitVolume_ball z hR]
  exact H.balls z R hR q hq s hs

/- No regular point, Euclidean volume, limit family, scalar stability,
or noncompactness assumption needs to be supplied by the caller. -/
example
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R →
      c * R^(2*n) ≤ (g.volumeMeasure (ball q R)).toReal :=
  K.theorem_1_8_via_compactness ha hdim hc hd hb hsize

end KahlerRigidity.Liu.ParallelComplexStructure
