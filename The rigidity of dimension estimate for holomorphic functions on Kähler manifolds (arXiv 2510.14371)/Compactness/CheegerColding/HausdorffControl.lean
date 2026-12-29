import CheegerColding.VolumePowers
import CheegerColding.DensityCover

/-!
# Hausdorff bounds and dimension of noncollapsed limits

All Ricci limits under consideration have locally finite Hausdorff
measure in the source dimension. This measure is absolutely continuous
with respect to every renormalized limit measure obtained above.
Noncollapse gives mutual absolute continuity and the exact dimension
of every nonempty open set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
  {n m : ℕ} {K : ℝ}

section
variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular]

theorem RelativeVolumeComparison.hausdorff_control
    (h : RelativeVolumeComparison μ (modelVolume n (K^2))) (hn : 1 ≤ n)
    (ho : 0 < μ.real (ball o 1)) :
    IsFiniteMeasureOnCompacts (μH[(n:ℝ)] : Measure Y) ∧
      (μH[(n:ℝ)] : Measure Y) ≪ μ ∧ ∀ s : Set Y, dimH s ≤ n := by
  have hbound (R : ℝ) (hR : 0 < R) :
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ s ⊆ closedBall o R, μH[(n:ℝ)] s ≤ D * μ s := by
    obtain ⟨C,hc,hcf,hh⟩ := h.lower_power_uniform hn ho hR
    exact ⟨8^n*C,ENNReal.mul_ne_top (by finiteness) hcf,
      fun s hs => hausdorff_le_of_ball_lower hc hcf (fun x hx => hh x (hs hx))⟩
  have hfin : IsFiniteMeasureOnCompacts (μH[(n:ℝ)] : Measure Y) := by
    constructor
    intro s hs
    obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall o
    obtain ⟨D,hD,hh⟩ := hbound (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    exact (hh s (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))).trans_lt
      (ENNReal.mul_lt_top hD.lt_top hs.measure_lt_top)
  let B (j : ℕ) := closedBall o ((j : ℝ)+1)
  have hcover (s : Set Y) : s ⊆ ⋃ j, s ∩ B j := by
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_gt (dist x o)
    exact mem_iUnion.mpr ⟨j,hx,mem_closedBall.mpr (by linarith)⟩
  refine ⟨hfin,?_,?_⟩
  · intro s hs
    refine measure_mono_null (hcover s) (measure_iUnion_null fun j => ?_)
    obtain ⟨D,_,hh⟩ := hbound ((j:ℝ)+1) (by positivity)
    exact nonpos_iff_eq_zero.mp ((hh (s ∩ B j) inter_subset_right).trans
      (by rw [measure_mono_null inter_subset_left hs,mul_zero]))
  · intro s
    apply (dimH_mono (hcover s)).trans
    rw [dimH_iUnion]
    apply iSup_le
    intro j
    have hf : μH[(n:ℝ)] (B j) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
    have hd : dimH (B j) ≤ n := by
      simpa using dimH_le_of_hausdorffMeasure_ne_top (d := (n:ℝ≥0)) (s := B j) (by simpa using hf)
    exact (dimH_mono inter_subset_right).trans hd

theorem absolutelyContinuous_of_model_upper (hn : 1 ≤ n)
    (hb : ∀ x : Y, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ modelVolume n (K^2) r) :
    μ ≪ μH[(n:ℝ)] := by
  obtain ⟨C,hp,hf,hb'⟩ := upper_power_uniform hn hb
  intro s hs
  have h := Measure.le_iff'.mp (le_hausdorff_of_ball_upper hp hf hb') s
  rw [Measure.smul_apply,smul_eq_mul,hs,mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

omit [ProperSpace Y] [μ.Regular] in
theorem dimension_of_positive_measure {s : Set Y} (hμ : μ ≪ μH[(n:ℝ)])
    (hd : dimH s ≤ n) (hs : μ s ≠ 0) : dimH s = n := by
  have hn : μH[(n:ℝ)] s ≠ 0 := fun h => hs (hμ h)
  refine le_antisymm hd ?_
  simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := (n:ℝ≥0)) (s := s) (by simpa using hn)

end

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i} {k : ℕ → ℝ}

theorem PointedLimit.dimension_le (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) (s : Set Y) :
    dimH s ≤ ↑(m+1 : ℕ) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (X i) := fun i => borel (X i)
  let _ : ∀ i, BorelSpace (X i) := fun i => ⟨rfl⟩
  obtain ⟨_,μ,_,_,hreg,_,hunit,h,_⟩ := L.renormalized_volume M hk
  let _ := hreg
  have h₁ : 0 < μ.real (ball o 1) := by rw [Measure.real,hunit,ENNReal.toReal_one]; norm_num
  exact (h.hausdorff_control (by omega) h₁).2.2 s

theorem PointedLimit.dimension_of_noncollapse [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {v : ℝ} (hv : 0 < v) (hnc : ∀ᶠ i in atTop, v ≤ (M i).volume.real (ball (p i) 1))
    {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) : dimH U = ↑(m+1 : ℕ) := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨_,μ,_,_,hreg,h,hv',_,hb⟩ := L.raw_volume M hk
  let _ := hreg
  obtain ⟨h₁,hpos⟩ := hv' v hv hnc
  let _ := hpos
  have hd := (h.hausdorff_control (by omega) (hv.trans_le h₁)).2.2 U
  exact dimension_of_positive_measure (absolutelyContinuous_of_model_upper (n := m+1)
    (K := K) (by omega) (fun x r hr => (hb x r hr).1)) hd (hU.measure_ne_zero μ hne)

end CheegerColding
