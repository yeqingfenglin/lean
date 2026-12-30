import Applications.KahlerCompactness
import CheegerColding.CollapsedDimension

/-!
# The dimension argument at the start of Section 4.1

Bound the Hausdorff dimension of the whole limit at infinity. The
regular points are dense for the same normalized measure. A tangent
at any of these points has strictly smaller rank than the source.
The diagonal retains the centers, scales and both volume normalizations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding
open _root_.CheegerColding.KahlerBridge
open _root_.CheegerColding.BlowDown (NormalizedLimit EuclideanDiagonal unitVolume)

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)


/-- Every proper limit at infinity of a collapsed source has Hausdorff
dimension at most twice the complex dimension minus one. -/
theorem dimension_at_infinity {Y : Type} [MetricSpace Y] [ProperSpace Y]
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {p : X} {o : Y} (h : AtInfinity p o)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    dimH (Set.univ : Set Y) ≤ ((2*n-1:ℕ):ℝ≥0∞) := by
  let M := K.ricciSource hc hd hb
  have hi : _root_.CheegerColding.BlowDown.AtInfinity p o := by
    simpa only [_root_.CheegerColding.BlowDown.AtInfinity,AtInfinity,ballApprox_iff] using h
  have hz : _root_.CheegerColding.BlowDown.asymptoticRatio M p = 0 :=
    le_antisymm (not_lt.mp (fun hpos =>
      hneg ((_root_.CheegerColding.BlowDown.maximalVolumeGrowth_iff M p hdim).mpr hpos)))
      (_root_.CheegerColding.BlowDown.asymptoticRatio_nonneg M p)
  rw [show 2*n-1 = m by omega]
  exact hi.collapsed_dimension M (by omega) hz

/-- First choose the limit of a prescribed sequence. Every nonempty
open set in that same limit contains a regular point with the claimed
lower-dimensional Euclidean approximation on the original source. -/
theorem section_four_geometry
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (hr : Tendsto R atTop atTop) (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y) (ν : Measure Y)
      (B : BlowDown X o), StrictMono φ ∧ KahlerRigidity.CheegerColding.HasSegments Y ∧
      B.scale = R ∘ φ ∧ (∀ i, B.center i = p) ∧ AtInfinity p o ∧
      NormalizedLimit o g.volumeMeasure ν B.radii B.sample ∧
      dimH (Set.univ : Set Y) ≤ ((2*n-1:ℕ):ℝ≥0∞) ∧
      ∀ U : Set Y, IsOpen U → U.Nonempty →
        ∃ q ∈ U, ∃ j < 2*n, TangentAt q (0 : Flat j) ∧
          _root_.CheegerColding.IsRegularPoint.{0} j q ∧
          Nonempty (EuclideanDiagonal g.volumeMeasure (2*n) j B.radii B.sample q) := by
  obtain ⟨φ,Y,dY,hY,bY,hB,o,ν,B,hφ,hs,hsc,hc',hi,H,hreg⟩ :=
    K.compactness_at_infinity hdim hc hd hb p R hR hr
  let _ : MetricSpace Y := dY
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := bY
  let _ : BorelSpace Y := hB
  have hdY := K.dimension_at_infinity hdim hc hd hb hi hneg
  refine ⟨φ,Y,dY,hY,bY,hB,o,ν,B,hφ,hs,hsc,hc',hi,H,hdY,?_⟩
  intro U hU hne
  let _ := H.support
  obtain ⟨q,hq,j,hj,ht,hregular,hdiag⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_ne_zero ν hne) (ae_restrict_of_ae hreg)
  have hi' : _root_.CheegerColding.BlowDown.AtInfinity p o := by
    simpa only [_root_.CheegerColding.BlowDown.AtInfinity,AtInfinity,ballApprox_iff] using hi
  have ht' : _root_.CheegerColding.BlowDown.TangentAt q (0 : Flat j) := by
    simpa only [_root_.CheegerColding.BlowDown.TangentAt,TangentAt,ballApprox_iff] using ht
  rw [show 2*n-1 = m by omega] at hdY
  have hj' := hi'.moving.rank_lt_of_dimension (K.ricciSource hc hd hb)
    (by omega) hdY (hj.trans_eq hdim.symm) ht'
  exact ⟨q,hq,j,hj'.trans_eq hdim,ht,hregular,(hdiag hneg).2⟩

/-- The measured Euclidean limit used in both parts of Section 4. -/
theorem collapsed_measured_limit_paper
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ j < 2*n, ∃ B : BlowDown X (0 : Flat j), Collapsing B g.volumeMeasure n ∧
      NormalizedLimit 0 g.volumeMeasure (unitVolume j) B.radii B.sample ∧
      B.WeakVolume g.volumeMeasure B.coordinates := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (i:ℝ)).le) tendsto_natCast_atTop_atTop
  obtain ⟨_,Y,dY,_,_,_,o,_,_,_,_,_,_,_,_,_,hreg⟩ :=
    K.section_four_geometry hdim hc hd hb p (fun i => (i:ℝ)+1) (by intro i; positivity) ht hneg
  let _ : MetricSpace Y := dY
  obtain ⟨q,_,j,hj,_,_,⟨E⟩⟩ := hreg (ball o 1) isOpen_ball (nonempty_ball.mpr zero_lt_one)
  exact ⟨j,hj,E.toKahler,E.collapsing,E.measured,weak_volume (K.ricciSource hc hd hb) E.toKahler⟩

end KahlerRigidity.Liu.ParallelComplexStructure
