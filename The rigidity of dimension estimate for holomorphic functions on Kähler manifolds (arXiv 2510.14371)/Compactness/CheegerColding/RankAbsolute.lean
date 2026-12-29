import CheegerColding.TangentCover
import CheegerColding.NullCover
import CheegerColding.RankCharts

/-!
# Absolute continuity of a renormalized limit on each rank layer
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
    {w : ℕ → ℝ≥0∞} {j : ℕ} {S : Set Y}

theorem TangentAt.compact_null_bound (A : TangentAt z (0 : EuclideanSpace ℝ (Fin j)))
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hS : IsCompact S) (hn : S.Nonempty) (hnull : μH[(j:ℝ)] S = 0) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ i in atTop, μ (S ∩ closedBall z (1/4*(A.scale i).val)) ≤
        ENNReal.ofReal q * μ (closedBall z (1/4*(A.scale i).val)) := by
  obtain ⟨τ,hτ,h⟩ := A.cover_bound (EuclideanSpace.basisFun (Fin j) ℝ) hm M hk hw H hq
  have hb := (H.weighted_geometry M hk hw).2.2
  filter_upwards [h] with i hi
  let R := 1/4 * (A.scale i).val
  have hr := (A.scale i).property
  have hR : 0 < R := mul_pos (by norm_num) hr
  obtain ⟨I,b,r,hr',hc,hs⟩ := compact_null_cover hS hn hnull hr
    (mul_pos hτ (pow_pos hr j))
  have hsub : S ∩ closedBall z R ⊆ (ball z R ∩ ballUnion I b r) ∪ sphere z R := by
    rintro x ⟨hx,hx'⟩
    rcases (mem_closedBall.mp hx').eq_or_lt with he|he
    · exact Or.inr (mem_sphere.mpr he)
    exact Or.inl ⟨mem_ball.mpr he,hc hx⟩
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  rw [hb z R hR,add_zero]
  exact (hi I b r (fun l _ => ⟨(hr' l).1,(hr' l).2.le⟩) hs.le).trans
    (mul_le_mul_right (measure_mono ball_subset_closedBall) _)

theorem MeasuredLimit.compact_null_in_layer
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hS : IsCompact S) (hs : S ⊆ rankLayer j Y) (hnull : μH[(j:ℝ)] S = 0) :
    μ S = 0 := by
  let _ := H.regular
  let _ := (H.weighted_geometry M hk hw).1
  by_contra hpos
  obtain ⟨x,hx,hd,l,_,hl,⟨A⟩,_⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    ((IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S 1).and (ae_restrict_of_ae (H.ae_rankLayer hm M hk hw)))
  obtain rfl := rankLayer_unique (hs hx) hl
  let r (i : ℕ) := 1/4*(A.scale i).val
  have hr (i : ℕ) : 0 < r i := mul_pos (by norm_num) (A.scale i).property
  have hlim : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using A.vanishes.const_mul (1/4)) (Eventually.of_forall hr)
  have h := hd (fun _ => x) r hlim (Eventually.of_forall fun i =>
    mem_closedBall_self (by rw [one_mul]; exact (hr i).le))
  have hhalf : ENNReal.ofReal (1/2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨i,hi,hb⟩ := ((h.eventually (lt_mem_nhds hhalf)).and
    (A.compact_null_bound hm M hk hw H hS ⟨x,hx⟩ hnull (by norm_num : (0:ℝ) < 1/2))).exists
  exact hi.not_ge (ENNReal.div_le_of_le_mul hb)

/-- No noncollapse bound or common positive lower bound on the weights is needed. -/
theorem MeasuredLimit.rank_absolutelyContinuous
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ) (j : ℕ) :
    μ.restrict (rankLayer j Y) ≪ μH[(j:ℝ)] := by
  intro A hA
  obtain ⟨T,hT,hmeas,hnull⟩ := exists_measurable_superset_of_null hA
  apply measure_mono_null hT
  rw [Measure.restrict_apply hmeas]
  by_contra hpos
  obtain ⟨B,hB,hc,hp,hs,_⟩ :=
    H.distance_piece_in_layer hm M hk hw (by norm_num : (1:ℝ) < 2) hmeas hpos
  exact hp.ne' (H.compact_null_in_layer hm M hk hw hc hs (measure_mono_null hB hnull))

end CheegerColding