import CheegerColding.ManyFrames
import CheegerColding.WeightedGeometry

/-!
# Extracting a single distance frame on a set of positive mass

The rank locus and the set where a frame works may be nonmeasurable.
Differentiation for arbitrary sets suffices, using outer measure throughout.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {ε : ℝ} {j : ℕ}

theorem MeasuredLimit.positive_distance_frame
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hε : 0 < ε) {S : Set Y} (hs : μ S ≠ 0)
    (ht : ∀ x ∈ S, Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j)))) :
    ∃ F : DistanceFrame j Y, μ {x | x ∈ S ∧ F.Accurate ε x} ≠ 0 := by
  let _ := H.regular
  obtain ⟨hl,hc,hb⟩ := H.weighted_geometry M hk hw
  let _ := hl
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 1)
  obtain ⟨A⟩ := ht x hx
  let r (i : ℕ) := 1/32*(A.scale i).val
  have hr (i) : 0 < r i := mul_pos (by norm_num) (A.scale i).property
  have hlim : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using A.vanishes.const_mul (1/32)) (Eventually.of_forall hr)
  have h := hd (fun _ => x) r hlim (Eventually.of_forall fun i =>
    mem_closedBall_self (by rw [one_mul]; exact (hr i).le))
  have hhalf : ENNReal.ofReal (1/2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨i,hi,F,hF⟩ := ((h.eventually (lt_mem_nhds hhalf)).and
    (A.many_distance_frames hm M hk hw H hc hε)).exists
  refine ⟨F,fun hn => hi.not_ge (ENNReal.div_le_of_le_mul ?_)⟩
  let B := {y | y ∈ ball x (r i) ∧ ¬F.Accurate ε y}
  let G := {y | y ∈ S ∧ F.Accurate ε y}
  have hsub : S ∩ closedBall x (r i) ⊆ B ∪ G ∪ sphere x (r i) := by
    rintro y ⟨hy,hy'⟩
    rcases (mem_closedBall.mp hy').eq_or_lt with he|he
    · exact Or.inr (mem_sphere.mpr he)
    by_cases hf : F.Accurate ε y
    · exact Or.inl (Or.inr ⟨hy,hf⟩)
    exact Or.inl (Or.inl ⟨mem_ball.mpr he,hf⟩)
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  rw [hb x _ (hr i),add_zero]
  apply (measure_union_le _ _).trans
  rw [show μ G = 0 from hn,add_zero]
  exact hF.trans (mul_le_mul_right (measure_mono ball_subset_closedBall) _)

theorem MeasuredLimit.ae_distance_frame
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (j : ℕ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, Nonempty (TangentAt x (0 : EuclideanSpace ℝ (Fin j))) →
      ∃ F : DistanceFrame j Y, F.Accurate ε x := by
  rw [ae_iff]
  by_contra h
  obtain ⟨F,hF⟩ := H.positive_distance_frame hm M hk hw (j := j) hε h
    (fun _ hx => (Classical.not_imp.mp hx).1)
  apply hF
  apply measure_mono_null _ (measure_empty (μ := μ))
  exact fun _ hx => ((Classical.not_imp.mp hx.1).2 ⟨F,hx.2⟩).elim

end CheegerColding
