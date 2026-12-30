import Applications.RadialFrequencyVariation
import CheegerColding.MeanBound

/-!
# Differentiation of the two radial moments
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {R t : ℝ} {u f q : X → ℝ}

theorem integral_deriv (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) (r : ℝ)
    {F G : ℝ → X → ℝ} (ht : 0 < t)
    (hF : ∀ t, Continuous (F t))
    (hG : ∀ t, 0 < t → ∀ x, ContinuousAt (Function.uncurry G) (t,x))
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt (fun t => ∫ x in ball p r, F t x ∂μ) (∫ x in ball p r, G t x ∂μ) t := by
  let S := Icc (t/2) (2*t) ×ˢ closedBall p r
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn
    (f := Function.uncurry G) (fun y hy =>
      (hG _ ((half_pos ht).trans_le hy.1.1) y.2).continuousWithinAt)
  have hn : Ioo (t/2) (2*t) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht,by linarith⟩
  have hc : Continuous (G t) := continuous_iff_continuousAt.mpr fun x =>
    (hG t ht x).comp (continuousAt_const.prodMk continuousAt_id)
  have hfin : μ (ball p r) ≠ ⊤ := ne_of_lt
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    (integrable_ball_of_continuous (ν:=μ) (hF t) p r) hc.aestronglyMeasurable
    ?_ (integrableOn_const (C:=M) hfin) ?_).2
  · filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_ball] with x hx s hs
    exact hM (s,x) ⟨Ioo_subset_Icc_self hs,ball_subset_closedBall hx⟩
  · exact Eventually.of_forall fun x s hs => hd _ ((half_pos ht).trans hs.1) x

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem dHeight_continuousAt (ht : 0 < t) (hr : 0 < R) (β : ℝ)
    (hu : Continuous u) (hf : Continuous f) (x : X) :
    ContinuousAt (Function.uncurry fun (s : ℝ) (y : X) => dHeight β R (u y) (f y) s) (t,x) := by
  have hw := weight_smooth.continuous
  have hw' := (contDiff_infty_iff_deriv.mp weight_smooth).2.continuous
  simp only [dHeight]
  fun_prop (disch := first | positivity | exact Or.inl ht.ne')

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem dFlux_continuousAt (ht : 0 < t) (hr : 0 < R) (β α : ℝ)
    (hu : Continuous u) (hf : Continuous f) (hq : Continuous q) (x : X) :
    ContinuousAt (Function.uncurry fun (s : ℝ) (y : X) => dFlux β α R (u y) (f y) (q y) s)
      (t,x) := by
  have hw := weight_smooth.continuous
  have hk := kernel_smooth.continuous
  have hw' := (contDiff_infty_iff_deriv.mp weight_smooth).2.continuous
  simp only [dFlux,dMass,dHeight]
  fun_prop (disch := first | positivity | exact Or.inl ht.ne')

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem height_continuous (hu : Continuous u) (hf : Continuous f) (β R t : ℝ) :
    Continuous (fun x => height β R (u x) (f x) t) := by
  have hw := weight_smooth.continuous
  unfold height
  fun_prop

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem flux_continuous (hu : Continuous u) (hf : Continuous f) (hq : Continuous q)
    (β α R t : ℝ) :
    Continuous (fun x => flux β α R (u x) (f x) (q x) t) := by
  have hk := kernel_smooth.continuous
  have hw := weight_smooth.continuous
  unfold flux mass height
  fun_prop

theorem height_integral_deriv (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) (r : ℝ)
    (ht : 0 < t) (hr : 0 < R) (β : ℝ) (hu : Continuous u) (hf : Continuous f) :
    HasDerivAt (fun t => ∫ x in ball p r, height β R (u x) (f x) t ∂μ)
      (∫ x in ball p r, dHeight β R (u x) (f x) t ∂μ) t :=
  integral_deriv μ p r (G:=fun t x => dHeight β R (u x) (f x) t)
    ht (height_continuous hu hf β R) (fun _ ht => dHeight_continuousAt ht hr β hu hf)
    (fun _ ht x => height_deriv ht hr β (u x) (f x))

theorem flux_integral_deriv (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) (r : ℝ)
    (ht : 0 < t) (hr : 0 < R) (β α : ℝ) (hu : Continuous u) (hf : Continuous f)
    (hq : Continuous q) :
    HasDerivAt (fun t => ∫ x in ball p r, flux β α R (u x) (f x) (q x) t ∂μ)
      (∫ x in ball p r, dFlux β α R (u x) (f x) (q x) t ∂μ) t :=
  integral_deriv μ p r (G:=fun t x => dFlux β α R (u x) (f x) (q x) t)
    ht (flux_continuous hu hf hq β α R)
    (fun _ ht => dFlux_continuousAt ht hr β α hu hf hq)
    (fun _ ht x => flux_deriv ht hr β α (u x) (f x) (q x))

end CheegerColding.RadialFrequency
