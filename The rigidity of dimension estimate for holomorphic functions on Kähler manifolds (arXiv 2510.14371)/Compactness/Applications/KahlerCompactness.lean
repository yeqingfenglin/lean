import Applications.KahlerRigidity
import CheegerColding.CompactnessAtInfinity

/-!
# Compactness in the hypotheses and notation of the Kähler paper

The first limit retains the prescribed scales. At a regular point the
second approximation is composed with the first one on a subsequence.
The moving Euclidean limit has the original Kähler library's type and
uses its original measurable coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding.BlowDown

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : Y}

def radii (B : BlowDown X o) (i : ℕ) : Set.Ioi (0 : ℝ) := ⟨B.scale i,B.pos i⟩

end KahlerRigidity.CheegerColding.BlowDown

namespace CheegerColding.KahlerBridge

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : Y}
    {r : ℕ → Set.Ioi (0 : ℝ)} {f : ℕ → Y → X}

/-- Use the very same maps to make the comparison object in the paper. -/
def toBlowDown (h : BlowDown.Approximates o r f)
    (hr : Tendsto (fun i => (r i).val) atTop atTop) :
    KahlerRigidity.CheegerColding.BlowDown X o where
  sample := f
  scale i := (r i).val
  pos i := (r i).property
  grows := hr
  approx R hR ε hε := (h R hR ε hε).mono fun _ hi => ballApprox_iff.mp hi

end CheegerColding.KahlerBridge

namespace CheegerColding.BlowDown.EuclideanDiagonal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    {μ : Measure X} {n j : ℕ} {q : Y}
    {r : ℕ → Set.Ioi (0 : ℝ)} {f : ℕ → Y → X}
    (E : EuclideanDiagonal μ (2*n) j r f q)

def toKahler : KahlerRigidity.CheegerColding.BlowDown X (0 : Flat j) :=
  KahlerBridge.toBlowDown E.measured.metric E.grows

theorem center_eq (i : ℕ) : E.toKahler.center i = f (E.index i) q :=
  congrArg (f (E.index i)) (E.base i)

theorem scale_eq (i : ℕ) :
    E.toKahler.scale i = (r (E.index i)).val * (E.zoom i).val := rfl

theorem collapsing : KahlerRigidity.CheegerColding.Collapsing E.toKahler μ n := by
  simp only [KahlerRigidity.CheegerColding.Collapsing,center_eq,scale_eq]
  exact E.collapse

end CheegerColding.BlowDown.EuclideanDiagonal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding
open _root_.CheegerColding.KahlerBridge
open _root_.CheegerColding.BlowDown (NormalizedLimit EuclideanDiagonal unitVolume)

variable {m n d j : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- For each prescribed sequence of radii, an actual pointed measured
limit at infinity. If maximal growth fails, almost every point has a
strictly lower-dimensional Euclidean diagonal. -/
theorem compactness_at_infinity
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (hr : Tendsto R atTop atTop) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y) (ν : Measure Y)
      (B : BlowDown X o), StrictMono φ ∧ KahlerRigidity.CheegerColding.HasSegments Y ∧
      B.scale = R ∘ φ ∧ (∀ i, B.center i = p) ∧ AtInfinity p o ∧
      NormalizedLimit o g.volumeMeasure ν B.radii B.sample ∧
      ∀ᵐ y ∂ν, ∃ j ≤ 2*n, TangentAt y (0 : Flat j) ∧
        _root_.CheegerColding.IsRegularPoint.{0} j y ∧
        (¬MaximalVolumeGrowth g.volumeMeasure n → j < 2*n ∧
          Nonempty (EuclideanDiagonal g.volumeMeasure (2*n) j B.radii B.sample y)) := by
  let M := K.ricciSource hc hd hb
  let r : ℕ → Set.Ioi (0 : ℝ) := fun i => ⟨R i,hR i⟩
  obtain ⟨φ,Y,dY,hY,bY,hB,o,ν,f,hφ,hs,hc',H,hInf,hreg⟩ :=
    _root_.CheegerColding.BlowDown.compactness_at_infinity M (by omega) p r hr
  let _ : MetricSpace Y := dY
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := bY
  let _ : BorelSpace Y := hB
  let B := toBlowDown H.metric (hr.comp hφ.tendsto_atTop)
  refine ⟨φ,Y,dY,hY,bY,hB,o,ν,B,hφ,hs,rfl,hc',?_,H,?_⟩
  · simpa only [_root_.CheegerColding.BlowDown.AtInfinity,AtInfinity,ballApprox_iff] using hInf
  · filter_upwards [hreg] with y hy
    obtain ⟨j,hj,ht,hregular,hdiag⟩ := hy
    refine ⟨j,hj.trans_eq hdim,?_,hregular,fun hneg => ?_⟩
    · simpa only [_root_.CheegerColding.BlowDown.TangentAt,TangentAt,ballApprox_iff] using ht
    have hz : _root_.CheegerColding.BlowDown.asymptoticRatio M p = 0 :=
      le_antisymm (not_lt.mp (fun h =>
        hneg ((_root_.CheegerColding.BlowDown.maximalVolumeGrowth_iff M p hdim).mpr h)))
        (_root_.CheegerColding.BlowDown.asymptoticRatio_nonneg M p)
    have h := hdiag hz
    rw [hdim] at h
    exact h

/-- The input to the holomorphic compactness argument. All three
conclusions refer to the same moving centers, scales and samples.
No hypothesis about the size of a space of functions is present. -/
theorem collapsed_measured_limit
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ j < 2*n, ∃ B : BlowDown X (0 : Flat j), Collapsing B g.volumeMeasure n ∧
      NormalizedLimit 0 g.volumeMeasure (unitVolume j) B.radii B.sample ∧
      B.WeakVolume g.volumeMeasure B.coordinates := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (i:ℝ)).le) tendsto_natCast_atTop_atTop
  obtain ⟨_,Y,dY,hY,bY,hB,o,ν,B,_,_,_,_,_,H,hreg⟩ :=
    K.compactness_at_infinity hdim hc hd hb p (fun i => (i:ℝ)+1) (by intro i; positivity) ht
  let _ : MetricSpace Y := dY
  let _ : ProperSpace Y := hY
  let _ : MeasurableSpace Y := bY
  let _ : BorelSpace Y := hB
  obtain ⟨q,_,j,_,_,_,hdiag⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show ν (ball o 1) ≠ 0 by rw [H.unit]; exact one_ne_zero) (ae_restrict_of_ae hreg)
  obtain ⟨hj,⟨E⟩⟩ := hdiag hneg
  exact ⟨j,hj,E.toKahler,E.collapsing,E.measured,weak_volume (K.ricciSource hc hd hb) E.toKahler⟩

end KahlerRigidity.Liu.ParallelComplexStructure
