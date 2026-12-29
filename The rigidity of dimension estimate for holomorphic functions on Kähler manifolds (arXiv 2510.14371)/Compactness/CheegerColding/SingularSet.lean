import CheegerColding.SingularStrata
import CheegerColding.FullRank
import CheegerColding.VolumeRigidity

/-!
# The singular set and the highest potentially singular stratum

A single full rank tangent gives unit density. This in turn
determines every tangent at that point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}

def singularSet (n : ℕ) (Y : Type*) [MetricSpace Y] : Set Y :=
  {z : Y | ¬IsRegularPoint.{0} n z}

omit [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] in
theorem TangentAt.dimension_le {T : Type*} [MetricSpace T] [ProperSpace T] {v : T}
    (A : TangentAt z v) (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) (U : Set T) :
    dimH U ≤ ↑(m+1:ℕ) := by
  obtain ⟨Z,d,q,κ,N,hκ,⟨P⟩⟩ := L.smooth_blowup M hk (fun _ => z) A.scale A.vanishes A.limit
  obtain ⟨C,hC⟩ := hκ.bddAbove_range
  exact P.dimension_le N (K := C) (fun i => hC (mem_range_self i)) U

theorem MeasuredLimit.singular_eq_stratum (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    singularSet (m+1) Y = stratum m Y := by
  ext x
  constructor
  · intro hx T _ _ v A h
    have hs := A.limit.hasSegments
      (fun _ => Rescaling.hasSegments (L.hasSegments fun i => (M i).hasSegments) _)
    obtain ⟨e⟩ := h.full_rank hs v (A.dimension_le L M hk univ)
    exact hx ((H.regular_iff_unit_density hm M hk _).mpr (A.euclidean_density hm M hk H e).1)
  · intro hx h
    obtain ⟨T,d,v,hT,_,⟨A⟩⟩ := L.exists_tangent M hk x
    let _ := hT
    obtain ⟨e⟩ := h T v A
    have hs : SplitsLines T := by
      intro γ hγ
      obtain ⟨g,hg,_⟩ := A.splitting L hm M hk hγ
      exact ⟨g,hg⟩
    exact hx T v A ((hs.splitsEuclidean_iff (e.symm 0)).mpr ⟨e.symm,e.symm.isometry,rfl⟩)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem PointedLimit.singular_eq_stratum (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    singularSet (m+1) Y = stratum m Y := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,_⟩ := L.raw_volume M hk
  exact H.singular_eq_stratum hm (fun i => M (φ i)) (fun i => hk _)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem PointedLimit.singular_dimension_le (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1)) :
    dimH (singularSet (m+1) Y) ≤ (m:ℝ≥0∞) := by
  rw [L.singular_eq_stratum hm M hk]
  exact L.stratum_dimension hm M hk ha hnc m

end CheegerColding