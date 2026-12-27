import InteriorCMA.DensityMean
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Fixed-radius continuity and almost-everywhere recovery of ball means
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace InteriorCMA.Density
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x o : E} {s L m : ℝ} {g : E → ℝ}

theorem continuous_ball_mean (hi : Integrable g volume) (hs : 0 < s) :
    Continuous (ballMean g s) := by
  let F (p y : E) := (closedBall p s).indicator g y
  have he (p : E) : ballMean g s p =
      (s^Module.finrank ℝ E * volume.real (ball (0:E) 1))⁻¹ * ∫ y, F p y := by
    unfold F
    rw [ballMean_eq_setAverage _ _ hs,setAverage_eq,smul_eq_mul,
      Measure.addHaar_real_closedBall _ _ hs.le,integral_indicator measurableSet_closedBall]
  rw [show ballMean g s = _ from funext he]
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro p
  have hnull : ∀ᵐ y : E, y ∉ sphere p s := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure E) p hs.ne'
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) _ _ hi.norm
  · filter_upwards [hnull] with y hy
    have hne : dist y p ≠ s := hy
    have ht : Tendsto (fun z => dist y z) (𝓝 p) (𝓝 (dist y p)) :=
      (continuous_const.dist continuous_id).tendsto p
    apply tendsto_const_nhds.congr'
    rcases hne.lt_or_gt with h|h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with z hz
      simp only [F, indicator_of_mem (mem_closedBall.mpr h.le),
        indicator_of_mem (mem_closedBall.mpr hz.le)]
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with z hz
      simp only [F, indicator_of_notMem (show y ∉ closedBall p s from fun he =>
        h.not_ge (mem_closedBall.mp he)), indicator_of_notMem
          (show y ∉ closedBall z s from fun he => hz.not_ge (mem_closedBall.mp he))]
  · exact Eventually.of_forall fun z => (hi.indicator measurableSet_closedBall).aestronglyMeasurable
  · filter_upwards with z
    filter_upwards with y
    by_cases hy : y ∈ closedBall z s <;> simp [F,hy]

theorem ae_ball_mean (hi : Integrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun s : ℝ => ballMean g s x) (𝓝[>] 0) (𝓝 (g x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
    hi.locallyIntegrable 1] with x hx
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), x ∈ closedBall x (1*s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mem_closedBall_self (by simpa using (show 0 < s from hs).le)
  have h2 := hx (fun _ : ℝ => x) id tendsto_id h1
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (ballMean_eq_setAverage _ _ hs).symm

def extendZero (o : E) (g : E → ℝ) := (ball o 2).indicator g

theorem extend_integrable (hi : IntegrableOn g (ball o 2) volume) :
    Integrable (extendZero o g) volume := hi.integrable_indicator measurableSet_ball

theorem inside_mean (g : E → ℝ) (hs : 0 < s) (hsub : closedBall x s ⊆ ball o 2) :
    ballMean (extendZero o g) s x = ballMean g s x := by
  rw [ballMean_eq_setAverage _ _ hs,ballMean_eq_setAverage _ _ hs,setAverage_eq,setAverage_eq]
  congr 1
  exact setIntegral_congr_fun measurableSet_closedBall fun y hy => indicator_of_mem (hsub hy) _

end InteriorCMA.Density
