import CheegerColding.BlowDownIteration
import CheegerColding.BlowDownSplitting
import CheegerColding.BlowDownVolume
import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# The Cheeger–Colding hypotheses in the Kähler dimension theorem

This optional module uses the exact propositions of the Kähler project.
In particular the unnormalized volume estimate is proved independently
of the dimension of any space of holomorphic functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding.KahlerBridge

variable {m n : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem ballApprox_iff {y : Y} {f : Y → X} {r R ε : ℝ} :
    BlowDown.BallApprox y f r R ε ↔ KahlerRigidity.CheegerColding.BallApprox y f r R ε :=
  ⟨fun h => ⟨h.distortion,h.dense⟩,fun h => ⟨h.distortion,h.dense⟩⟩

theorem moving_iff {p : X} {y : Y} :
    BlowDown.MovingLimit p y ↔ KahlerRigidity.CheegerColding.MovingLimit p y := by
  simp only [BlowDown.MovingLimit,KahlerRigidity.CheegerColding.MovingLimit,ballApprox_iff]

theorem regular_at_infinity (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    KahlerRigidity.CheegerColding.HasRegularPointAtInfinity p := by
  simpa only [BlowDown.HasRegularPointAtInfinity,
    KahlerRigidity.CheegerColding.HasRegularPointAtInfinity,BlowDown.AtInfinity,
    KahlerRigidity.CheegerColding.AtInfinity,BlowDown.TangentAt,
    KahlerRigidity.CheegerColding.TangentAt,ballApprox_iff] using
    BlowDown.hasRegularPointAtInfinity M hm p

theorem splits_residual_lines (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    KahlerRigidity.CheegerColding.SplitsResidualLines p := by
  simpa only [BlowDown.SplitsResidualLines,KahlerRigidity.CheegerColding.SplitsResidualLines,
    moving_iff] using BlowDown.splitsResidualLines M hm p

theorem euclidean_moving_limit (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    ∃ j ≤ m+1, KahlerRigidity.CheegerColding.MovingLimit p (0 : BlowDown.Flat j) := by
  simpa only [moving_iff] using BlowDown.exists_euclidean_movingLimit M hm p

variable [MeasurableSpace X] [BorelSpace X]

theorem euclidean_volume_lower (M : RicciModel m 0 X) (hdim : m+1 = 2*n)
    (o : BlowDown.Flat (2*n)) :
    KahlerRigidity.CheegerColding.EuclideanVolumeLower M.volume n o := by
  simpa only [BlowDown.EuclideanVolumeLower,KahlerRigidity.CheegerColding.EuclideanVolumeLower,
    BlowDown.volumeRatio,KahlerRigidity.CheegerColding.volumeRatio,ballApprox_iff] using
    BlowDown.euclideanVolumeLower M hdim o

end CheegerColding.KahlerBridge

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding
open _root_.CheegerColding.KahlerBridge

variable {m n d j : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

def ricciSource (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) : _root_.CheegerColding.RicciModel m 0 X where
  g := g
  D := D
  complete := hc
  intrinsic := hd
  nonneg := le_rfl
  ricci := by
    intro x v
    simpa using K.ricci_nonneg hb x v

/-- The metric-input proof of the dimension theorem, now with both
geometric inputs discharged before invoking scalar stability. -/
theorem volume_growth_via_regular_point
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  have hm : 0 < m := by omega
  let M := K.ricciSource hc hd hb
  exact K.volume_growth_of_metric_inputs ha hm hdim hc hd hb
    (.inl (regular_at_infinity M hm p))
    (_root_.CheegerColding.KahlerBridge.euclidean_volume_lower M hdim 0) hsize

/-- The independent splitting argument can use the same Ricci bound. -/
theorem volume_growth_via_splitting
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  have hm : 0 < m := by omega
  let M := K.ricciSource hc hd hb
  exact K.volume_growth_of_line_splitting ha hm hdim hc hd hb
    (.inr (splits_residual_lines M hm p)) hsize

end KahlerRigidity.Liu.ParallelComplexStructure
