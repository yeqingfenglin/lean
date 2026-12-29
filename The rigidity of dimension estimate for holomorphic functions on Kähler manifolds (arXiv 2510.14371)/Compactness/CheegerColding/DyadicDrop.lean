import CheegerColding.FluxIntegral
import CheegerColding.VolumeDensity
import CheegerColding.PairStrip

/-!
# From dyadic flux to the Euclidean volume lower bound

At each smooth point the infinitesimal volume coefficient is exactly
the Euclidean one. A normalized harmonic frame gives a telescoping
bound at any larger working radius, with no additive error per scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric
open scoped ContDiff Manifold Bundle

def dyadicRadius (R : ℝ) (j : ℕ) : ℝ := R * (1/2 : ℝ)^j

theorem dyadicRadius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) : 0 < dyadicRadius R j := by
  unfold dyadicRadius
  positivity

theorem dyadicRadius_le {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : dyadicRadius R j ≤ R :=
  mul_le_of_le_one_right hR (pow_le_one₀ (by norm_num) (by norm_num))

theorem dyadicRadius_succ (R : ℝ) (j : ℕ) :
    dyadicRadius R (j+1) = dyadicRadius R j / 2 := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

theorem dyadicRadius_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (dyadicRadius R) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (fun j => dyadicRadius_pos hR j)⟩
  unfold dyadicRadius
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul R

theorem telescope_ofReal {A : ℕ → ℝ} {b : ℝ} {E : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (ht : Tendsto A atTop (𝓝 b))
    (he : ∀ j, ENNReal.ofReal (A (j+1) - A j) ≤ C * E j) :
    ENNReal.ofReal (b - A 0) ≤ C * ∑' j, E j := by
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.sub_const (A 0)))
  refine Eventually.of_forall fun j => ?_
  have h : ENNReal.ofReal (A j - A 0) ≤ C * ∑ i ∈ Finset.range j, E i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,mul_add,
        show A (j+1) - A 0 = (A j - A 0) + (A (j+1)-A j) by ring]
      exact ENNReal.ofReal_add_le.trans (add_le_add ih (he j))
  exact h.trans (mul_le_mul_right (ENNReal.sum_le_tsum (Finset.range j)) _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : ℕ} {k : ℝ}

def dyadicCost (n : ℕ) (μ : Measure X) (E : X → ℝ) (R : ℝ) (p : X) : ℝ≥0∞ :=
  ∑' j, scaleCost n μ E (dyadicRadius R j) p

theorem measurable_scaleCost [ProperSpace X] (n : ℕ) (μ : Measure X) [SFinite μ]
    {E : X → ℝ} (hE : Continuous E) (s : ℝ) : Measurable (scaleCost n μ E s) := by
  have hm : Measurable (Function.uncurry (timeCost (fun z => ENNReal.ofReal (E z)))) :=
    (measurable_segmentMinimum (ENNReal.continuous_ofReal.comp hE)).lintegral_prod_right'
  exact measurable_const.mul (measurable_lintegral_ball μ s hm)

theorem measurable_dyadicCost [ProperSpace X] (n : ℕ) (μ : Measure X) [SFinite μ]
    {E : X → ℝ} (hE : Continuous E) (R : ℝ) : Measurable (dyadicCost n μ E R) :=
  Measurable.tsum (fun _ => measurable_scaleCost n μ hE _)

theorem RicciModel.small_volume (M : RicciModel m k X) (p : X) :
    Tendsto (fun s => M.volume.real (ball p s) / s^(m+1)) (𝓝[>] 0)
      (𝓝 (euclideanUnitBallVolume (m+1))) := by
  have ht := (M.bishop_gromov_local le_rfl p zero_lt_one).2
  have ht' : Tendsto (fun s => M.volume.real (ball p s) / modelVolume (m+1) (k^2) s)
      (𝓝[>] 0) (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    rw [ENNReal.toReal_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply,ENNReal.toReal_div,Measure.real]
    rw [ENNReal.toReal_ofReal (modelVolume_pos (by omega) (sq_nonneg _) hs).le]
  have hh := ratio_to_euclidean (V := fun s => M.volume.real (ball p s)) (n := m+1)
    (by omega) k ht'
  have hv := euclideanUnitBallVolume_pos (m+1)
  have h := hh.mul_const (euclideanUnitBallVolume (m+1))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpos : 0 < s := hs
  field_simp

theorem RicciModel.volume_deficit (M : RicciModel m k X) (p : X)
    {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {E : X → ℝ} (he : Continuous E) (hn : ∀ y, 0 ≤ E y)
    {u : Fin (m+1) → X → ℝ}
    (F : letI := M.charts
         letI := M.smooth
         HarmonicFrame M.D p R B E u) :
    ENNReal.ofReal (euclideanUnitBallVolume (m+1) - M.volume.real (ball p R) / R^(m+1)) ≤
      ENNReal.ofReal (fluxConstant (m+1) B) * dyadicCost (m+1) M.volume E R p := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  have h := M.small_volume p |>.comp (dyadicRadius_tendsto hR)
  let A := fun j => M.volume.real (ball p (dyadicRadius R j)) / (dyadicRadius R j)^(m+1)
  rw [show M.volume.real (ball p R) / R^(m+1) = A 0 by simp [A,dyadicRadius]]
  apply telescope_ofReal (A := A) (E := fun j => scaleCost (m+1) M.volume E (dyadicRadius R j) p) h
  intro j
  unfold A
  rw [dyadicRadius_succ]
  exact F.flux_drop M.complete M.intrinsic (fun _ hr => M.sphere_null p hr)
    (dyadicRadius_pos hR j) (dyadicRadius_le hR.le j) hB he hn

end CheegerColding
