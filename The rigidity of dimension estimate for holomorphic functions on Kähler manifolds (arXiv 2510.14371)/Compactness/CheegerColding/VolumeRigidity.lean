import CheegerColding.MaximalVolume
import CheegerColding.RegularTangent

/-!
# Rigidity of maximal volume and the density criterion for regularity

Maximal volume at one center propagates across the limit. Every pair
can then be extended to a complete line. Splitting and the dimension
of the noncollapsed limit determine the Euclidean rank.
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

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem PointedLimit.euclidean_of_maximal (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun i => (M i).volume.real (ball (p i) r))
      atTop (𝓝 (euclideanUnitBallVolume (m+1)*r^(m+1)))) :
    Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  obtain ⟨C,hC⟩ := hk.bddAbove_range
  have hK (i : ℕ) : k i ≤ C := hC (mem_range_self i)
  have hp := euclideanUnitBallVolume_pos (m+1)
  have ht := hv 1 zero_lt_one
  rw [one_pow,mul_one] at ht
  have hnc := (ht.eventually (lt_mem_nhds (half_lt_self hp))).mono fun _ h => h.le
  have hd := L.dimension_of_noncollapse M hK (half_pos hp) hnc isOpen_univ ⟨o,mem_univ _⟩
  obtain ⟨φ,ν,hφ,⟨Q⟩,hreg,_,h₁,_,hb⟩ := L.raw_volume M hK
  let _ := hreg
  let _ := (h₁ _ (half_pos hp) hnc).2
  have hκ := hk.comp hφ.tendsto_atTop
  obtain ⟨hc,hu⟩ := Q.euclidean_comparison (fun i => M (φ i)) hκ
  have hrad := Q.radial_contraction hκ
    (Eventually.of_forall fun i => (M (φ i)).radial_comparison)
  have hall := hc.maximal_at_all hu (o := o) (fun R hR => tendsto_nhds_unique
    ((hb o R hR).2.2 (fun i => p (φ i)) (by simp [L.base]) _ tendsto_const_nhds).1
    ((hv R hR).comp hφ.tendsto_atTop))
  have hs : SplitsLines Y := by
    intro γ hγ
    obtain ⟨e,he,_⟩ := L.splitting hm M hk hγ
    exact ⟨e,he⟩
  exact hs.euclidean ((L.hasSegments fun i => (M i).hasSegments).complete_lines
    (fun a _ hx _ hD => hrad.extend_to (hall a) hx hD)) o hd

theorem TangentAt.euclidean_of_unit_density {T : Type*} [MetricSpace T]
    [ProperSpace T] {v : T} (A : TangentAt z v) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ)
    (h : Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 1)) :
    Nonempty (T ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,⟨P⟩,hvol⟩ := A.smooth_volume M hk H h
  exact P.euclidean_of_maximal hm N hκ (fun r hr => by simpa only [one_mul] using hvol r hr)

theorem MeasuredLimit.regular_iff_unit_density (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) (z : Y) :
    IsRegularPoint.{0} (m+1) z ↔ Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · intro h
    obtain ⟨T,d,v,hT,_,⟨A⟩⟩ := L.exists_tangent M hk z
    let _ := hT
    obtain ⟨e⟩ := h T v A
    exact (A.euclidean_density hm M hk H e).1
  · intro h T _ _ v A
    exact A.euclidean_of_unit_density hm M hk H h

end CheegerColding