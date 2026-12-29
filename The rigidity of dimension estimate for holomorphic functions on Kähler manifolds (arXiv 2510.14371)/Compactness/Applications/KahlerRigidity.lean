import Applications.KahlerMetric
import Applications.KahlerMeans
import CheegerColding.BlowDownCoordinates

/-!
# The measured blow-down argument for Theorem 1.8

The weak convergence theorem is applied to the original measurable
projections, without replacing them by a more convenient choice.
The scalar estimate therefore gives the defect required in the
Kähler theorem, with precisely its definition of normalized averages.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding.KahlerBridge

variable {m j : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem weak_volume (M : RicciModel m 0 X)
    (B : KahlerRigidity.CheegerColding.BlowDown X (0 : BlowDown.Flat j)) :
    B.WeakVolume M.volume B.coordinates := by
  let r : ℕ → Set.Ioi (0:ℝ) := fun i => ⟨B.scale i,B.pos i⟩
  have h : BlowDown.Approximates (0 : BlowDown.Flat j) r B.sample := by
    intro R hR ε he
    exact (B.approx _ hR _ he).mono fun _ hi => ballApprox_iff.mpr hi
  exact h.weakVolume_of_coordinates M
    (a := B.coordinates) ⟨B.coordinates_measurable,B.coordinates_close⟩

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

/-- A source estimate for all normalized sequences of arbitrary integral
growth order, with no collapse or rank requirement. -/
theorem euclidean_mean_defect [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (B : BlowDown X (0 : Flat j)) (p : X) (d : ℕ) :
    B.MeanDefect g.volumeMeasure (holomorphicAlgebra n) p d := by
  have hm : 0 < m := by omega
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  have hf := volume_ball_ne_top hc hd
  have hw : B.WeakVolume g.volumeMeasure B.coordinates :=
    weak_volume (K.ricciSource hc hd hb) B
  exact (B.measuredData hf hw).meanDefect_of_stable hf hg ht
    (fun _ hf => MDifferentiable.continuous hf) (K.mean_stable ha hm hdim hc hd hb B p d)

/-- The original measured proof with all geometric inputs supplied. -/
theorem volume_growth_via_measured_limits
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  have hm : 0 < m := by omega
  let M := K.ricciSource hc hd hb
  let _ : ProperSpace X := M.proper
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  have hf := volume_ball_ne_top hc hd
  have bg := (measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd
    (K.ricci_nonneg hb)).bishopGromov hf
  exact volume_growth_of_cheeger_colding bg hf (volume_ball_pos (g := g))
    (.inl (regular_at_infinity M hm p))
    (_root_.CheegerColding.KahlerBridge.euclidean_volume_lower M hdim 0) hg ht
    (fun _ _ B _ => weak_volume M B)
    (fun _ _ B _ => .inr (K.euclidean_mean_defect ha hdim hc hd hb B p (2*d))) hsize

end KahlerRigidity.Liu.ParallelComplexStructure
