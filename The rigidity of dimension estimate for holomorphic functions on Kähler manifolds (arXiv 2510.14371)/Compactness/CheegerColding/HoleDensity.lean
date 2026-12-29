import CheegerColding.HausdorffChart
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Negligible missing volume at density points of a Euclidean chart
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {j : ℕ} {Y : Type*} [MetricSpace Y] {K A : Set Y}
  {f : Y → EuclideanSpace ℝ (Fin j)} {x : Y} {D r R : ℝ}

theorem chart_density_point (hK : IsCompact K) (hf : Continuous f)
    (hpos : volume (f '' K) ≠ 0) (hD : 0 < D) :
    ∃ x ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      (5*D)^j * volume.real (closedBall (f x) (2*D*(1/4*t)) \ (f '' K)) ≤
        (ε * t^j) * euclideanUnitBallVolume j := by
  let S := f '' K
  have hS : MeasurableSet S := (hK.image hf).measurableSet
  obtain ⟨_,⟨x,hx,rfl⟩,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hS.compl))
  rw [indicator_of_notMem (show f x ∉ Sᶜ from fun h => h (mem_image_of_mem f hx))] at ht
  let B (s : ℝ) := closedBall (f x) s
  let p (s : ℝ) := volume.real (B s \ S) / volume.real (B s)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa only [p,B,measureReal_def,sdiff_eq,inter_comm,Function.comp_def,
      ENNReal.toReal_div,ENNReal.toReal_zero] using hh
  let L := 2*D*(1/4)
  have hL : 0 < L := by unfold L; positivity
  have hlim : Tendsto (fun t : ℝ => L*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [mul_zero,id_eq] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul L)
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hL ht
  have hlim' := (hp.comp hlim).const_mul ((5*D)^j * L^j)
  rw [mul_zero] at hlim'
  refine ⟨x,hx,?_⟩
  intro ε hε
  filter_upwards [hlim'.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with t ht ht'
  have htp : 0 < t := ht'
  have hB : volume.real (B (L*t)) = (L*t)^j * euclideanUnitBallVolume j := by
    unfold B
    rw [Measure.addHaar_real_closedBall _ _ (mul_pos hL htp).le,
      finrank_euclideanSpace,Fintype.card_fin]
    rfl
  have hV := euclideanUnitBallVolume_pos j
  have hn : volume.real (B (L*t)) ≠ 0 := by rw [hB]; positivity
  rw [← mul_assoc (2*D)]
  change (5*D)^j * volume.real (B (L*t) \ S) ≤ _
  calc
    _ = (5*D)^j * (p (L*t) * volume.real (B (L*t))) := by
      unfold p
      rw [div_mul_cancel₀ _ hn]
    _ = ((5*D)^j * L^j * p (L*t)) * t^j * euclideanUnitBallVolume j := by
      rw [hB,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.le (pow_pos htp _).le) hV.le

end CheegerColding