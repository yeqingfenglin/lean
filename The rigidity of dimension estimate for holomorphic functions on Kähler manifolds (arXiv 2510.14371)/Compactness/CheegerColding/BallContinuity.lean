import CheegerColding.MovingVolume

/-!
# Continuity of ball mass under relative comparison

A two-sided estimate with a fixed denominator gives joint continuity
in the center and positive radius. It applies to arbitrary comparison
profiles, including those for collapsed limit measures.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {V : ℝ → ℝ} {r : ℝ} {x : Y}

theorem RelativeVolumeComparison.moving_ball (h : RelativeVolumeComparison μ V)
    (hc : Continuous V) (hp : ∀ t, 0 < t → 0 < V t) (hr : 0 < r)
    {ι : Type*} {l : Filter ι} {w : ι → Y} {s : ι → ℝ}
    (hw : Tendsto w l (𝓝 x)) (hs : Tendsto s l (𝓝 r)) :
    Tendsto (fun i => μ.real (ball (w i) (s i))) l (𝓝 (μ.real (ball x r))) := by
  let a i := min r (s i - dist (w i) x)
  let b i := max r (s i + dist (w i) x)
  have hd := tendsto_iff_dist_tendsto_zero.mp hw
  have ha : Tendsto a l (𝓝 r) := by simpa [a] using (tendsto_const_nhds (x := r)).min (hs.sub hd)
  have hb : Tendsto b l (𝓝 r) := by simpa [b] using (tendsto_const_nhds (x := r)).max (hs.add hd)
  have hv := hp _ hr
  have ht {u : ι → ℝ} (hu : Tendsto u l (𝓝 r)) :
      Tendsto (fun i => μ.real (ball x r) * V (u i) / V r) l (𝓝 (μ.real (ball x r))) := by
    simpa [Function.comp_def,mul_div_cancel_right₀ _ hv.ne'] using
      ((hc.continuousAt.tendsto.comp hu).const_mul (μ.real (ball x r))).div_const (V r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht ha) (ht hb) ?_ ?_
  · filter_upwards [ha.eventually (lt_mem_nhds hr)] with i hi
    apply le_trans ((div_le_iff₀ hv).mpr (h x hi (min_le_left _ _)))
    apply measureReal_mono _ measure_ball_lt_top.ne
    apply ball_subset_ball'
    linarith only [show a i ≤ s i - dist (w i) x from min_le_right _ _,dist_comm x (w i)]
  · refine Eventually.of_forall fun i => ?_
    apply le_trans _ ((le_div_iff₀ hv).mpr (h x hr (le_max_left _ _)))
    apply measureReal_mono _ measure_ball_lt_top.ne
    apply ball_subset_ball'
    linarith only [show s i + dist (w i) x ≤ b i from le_max_right _ _,dist_comm x (w i)]

theorem RelativeVolumeComparison.continuousAt_ball (h : RelativeVolumeComparison μ V)
    (hc : Continuous V) (hp : ∀ t, 0 < t → 0 < V t) (hr : 0 < r) (x : Y) :
    ContinuousAt (fun s => μ.real (ball x s)) r :=
  h.moving_ball hc hp hr (w := fun _ => x) tendsto_const_nhds tendsto_id

theorem RelativeVolumeComparison.continuous_center (h : RelativeVolumeComparison μ V)
    (hc : Continuous V) (hp : ∀ t, 0 < t → 0 < V t) (hr : 0 < r) :
    Continuous (fun x => μ.real (ball x r)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    h.moving_ball hc hp hr tendsto_id (s := fun _ => r) tendsto_const_nhds

end CheegerColding
