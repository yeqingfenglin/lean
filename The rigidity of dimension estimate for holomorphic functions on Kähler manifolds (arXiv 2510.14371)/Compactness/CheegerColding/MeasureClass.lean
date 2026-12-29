import CheegerColding.ChartMeasure

/-!
# Uniqueness of the measure class on a metric Ricci limit

The two sequences may have different source dimensions, marked points,
curvature bounds and finite scalar weights. Only the metric limit space
is shared.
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
    {w : ℕ → ℝ≥0∞} {n : ℕ} {l : ℕ → ℝ} {C : ℝ} {v : ℕ → ℝ≥0∞}
    {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, BorelSpace (Z i)] {q : ∀ i, Z i} {P : PointedLimit z Z q} {ν : Measure Y}

theorem MeasuredLimit.weighted_absolutelyContinuous
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hn : 0 < n) (N : ∀ i, RicciModel n (l i) (Z i)) (hl : ∀ i, l i ≤ C)
    (hv : ∀ i, v i ≠ ⊤) (G : MeasuredLimit P (fun i => v i • (N i).volume) ν)
    (hν : ν ≠ 0) : μ ≪ ν := by
  intro A hA
  obtain ⟨T,hT,ht,hzero⟩ := exists_measurable_superset_of_null hA
  apply measure_mono_null hT
  by_contra hp
  have hμ : μ ≠ 0 := fun he => hp (by rw [he]; rfl)
  obtain ⟨B,hB,hc,hpos,j,_,hb⟩ := H.distance_piece hm M hk hw
    (by norm_num : (1:ℝ) < 2) ht hp
  have ha := (H.chart_hausdorff_equivalent hm M hk hw hμ (by norm_num : (0:ℝ) < 2) hc hb).1
  have ha' := (G.chart_hausdorff_equivalent hn N hl hv hν (by norm_num : (0:ℝ) < 2) hc hb).2
  have hz : ν.restrict B B = 0 := by
    rw [Measure.restrict_apply hc.measurableSet,inter_self]
    exact measure_mono_null hB hzero
  have hh := ha (ha' hz)
  rw [Measure.restrict_apply hc.measurableSet,inter_self] at hh
  exact hpos.ne' hh

theorem MeasuredLimit.measure_class_unique
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hn : 0 < n) (N : ∀ i, RicciModel n (l i) (Z i)) (hl : ∀ i, l i ≤ C)
    (hv : ∀ i, v i ≠ ⊤) (G : MeasuredLimit P (fun i => v i • (N i).volume) ν)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) : μ ≪ ν ∧ ν ≪ μ :=
  ⟨H.weighted_absolutelyContinuous hm M hk hw hn N hl hv G hν,
    G.weighted_absolutelyContinuous hn N hl hv hm M hk hw H hμ⟩

theorem MeasuredLimit.normalized_unit
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ) :
    μ (ball o 1) = 1 := by
  let _ := H.regular
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  have hp (s : ℝ) (hs : 0 < s) := modelVolume_pos (by omega : 1 ≤ m+1) (sq_nonneg K) hs
  have ht := (H.ball_volume_tendsto (continuous_modelVolume _ _) hp
    (Eventually.of_forall fun i => (M i).normalized_comparison (hk i) (p i))
    o p (by simp [L.base]) zero_lt_one _ tendsto_const_nhds).1
  have he : μ.real (ball o 1) = 1 := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
      change 1 = ((M i).normalizedVolume (p i)).real (ball (p i) 1)
      rw [Measure.real,(M i).normalizedVolume_unit,ENNReal.toReal_one]))
  have he' := congrArg ENNReal.ofReal he
  rwa [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,ENNReal.ofReal_one] at he'

theorem MeasuredLimit.normalized_measure_class
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ)
    (hn : 0 < n) (N : ∀ i, RicciModel n (l i) (Z i)) (hl : ∀ i, l i ≤ C)
    (G : MeasuredLimit P (fun i => (N i).normalizedVolume (q i)) ν)
    : μ ≪ ν ∧ ν ≪ μ := by
  have hμ := H.normalized_unit M hk
  have hν := G.normalized_unit N hl
  exact MeasuredLimit.measure_class_unique hm M hk (unit_weight_ne_top M p) H
    hn N hl (unit_weight_ne_top N q) G
    (by intro h; simp [h] at hμ) (by intro h; simp [h] at hν)

end CheegerColding