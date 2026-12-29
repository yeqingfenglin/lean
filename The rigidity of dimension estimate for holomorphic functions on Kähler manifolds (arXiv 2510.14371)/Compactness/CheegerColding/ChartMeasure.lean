import CheegerColding.ChartMass
import CheegerColding.RankAbsolute
import CheegerColding.HausdorffChart
import CheegerColding.WeightedSupport

/-!
# Mutual absolute continuity with Hausdorff measure on regular distance pieces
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
    {w : ℕ → ℝ≥0∞} {j : ℕ} {S : Set Y} {D : ℝ}

private theorem restrict_ac_of_compact_test {ν : Measure Y} (hs : IsCompact S)
    (hfin : ν S ≠ ⊤)
    (h : ∀ T ⊆ S, IsCompact T → μ T = 0 → ν T = 0) : ν.restrict S ≪ μ.restrict S := by
  let _ : IsFiniteMeasure (ν.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  intro A hA
  obtain ⟨B,hB,hm,hzero⟩ := exists_measurable_superset_of_null hA
  apply measure_mono_null hB
  rw [Measure.restrict_apply hm] at hzero
  by_contra hp
  have hpos : 0 < ν.restrict S (B ∩ S) := by
    rw [Measure.restrict_apply hm] at hp
    rw [Measure.restrict_apply' hs.measurableSet,inter_assoc,inter_self]
    exact pos_of_ne_zero hp
  obtain ⟨T,hT,hc,ht⟩ := (hm.inter hs.measurableSet).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) hpos
  rw [Measure.restrict_apply hc.measurableSet,inter_eq_left.mpr (hT.trans inter_subset_right)] at ht
  exact ht.ne' (h T (hT.trans inter_subset_right) hc (measure_mono_null hT hzero))

omit [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem RegularDistancePiece.mono {T : Set Y} (hs : RegularDistancePiece j D S) (ht : T ⊆ S) :
    RegularDistancePiece j D T := by
  obtain ⟨hl,hreg,F,hbi,r,hr,hc⟩ := hs
  exact ⟨ht.trans hl,fun x hx => hreg x (ht hx),F,hbi.mono ht le_rfl,r,hr,ht.trans hc⟩

theorem MeasuredLimit.chart_hausdorff_equivalent
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hn : μ ≠ 0) (hD : 0 < D) (hS : IsCompact S) (hs : RegularDistancePiece j D S) :
    μ.restrict S ≪ (μH[(j:ℝ)]).restrict S ∧ (μH[(j:ℝ)]).restrict S ≪ μ.restrict S := by
  have ha := (H.rank_absolutelyContinuous hm M hk hw j).restrict S
  rw [Measure.restrict_restrict_of_subset hs.1] at ha
  refine ⟨ha,((normalized_hausdorff_ac j).2.restrict S).trans ?_⟩
  let _ := H.weighted_full_support M hk hw hn
  let _ : Nonempty Y := ⟨o⟩
  obtain ⟨_,hreg,F,hbi,r,hr,hc⟩ := hs
  have hf := F.continuous_coordinates
  have hfin : μHE[j] S ≠ ⊤ := by
    obtain ⟨g,hg,hg'⟩ := hbi.inverse
    have hv := hg'.normalized_image_le hD j
    rw [hg.image_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hv
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hS.image hf).measure_lt_top.ne) hv
  apply restrict_ac_of_compact_test hS hfin
  intro T hT ht hz
  have hb := hbi.mono hT le_rfl
  have ht' := H.null_chart_volume hm M hk hw ht hf hD hb hr (hT.trans hc)
    (fun x hx => hreg x (hT hx)) hz
  obtain ⟨g,hg,hg'⟩ := hb.inverse
  have hv := hg'.normalized_image_le hD j
  rw [hg.image_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,ht',mul_zero] at hv
  exact nonpos_iff_eq_zero.mp hv

end CheegerColding