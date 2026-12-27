import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Bounded convergence on a subball

The smooth Hessians converge almost everywhere while the first derivatives
converge uniformly. Keeping all the approximants in a fixed compact set
also gives dominated convergence after polynomial operations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
noncomputable section

namespace PDEWeak.Rough
section

variable {X V W : Type*} [MetricSpace X] [MeasureSpace X] [MetricSpace V] [MetricSpace W]
  {o : X} {R : ℝ} {F : ℕ → X → V} {f : X → V}

structure BoundedLimit (o : X) (R : ℝ) (F : ℕ → X → V) (f : X → V) : Prop where
  cont : ∀ j, ContinuousOn (F j) (closedBall o R)
  bounded : ∃ S : Set V, IsCompact S ∧ ∀ᶠ j in atTop, MapsTo (F j) (closedBall o R) S
  limit : ∀ᵐ x ∂volume.restrict (ball o R), Tendsto (fun j => F j x) atTop (𝓝 (f x))

namespace BoundedLimit

theorem map (h : BoundedLimit o R F f) {g : V → W} (hg : Continuous g) :
    BoundedLimit o R (fun j x => g (F j x)) (fun x => g (f x)) := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  refine ⟨fun j => hg.comp_continuousOn (h.cont j), ⟨g '' S,hS.image hg,?_⟩,?_⟩
  · filter_upwards [hF] with j hj x hx using mem_image_of_mem g (hj hx)
  · filter_upwards [h.limit] with x hx using (hg.tendsto _).comp hx

theorem pair {G : ℕ → X → W} {g : X → W}
    (h : BoundedLimit o R F f) (k : BoundedLimit o R G g) :
    BoundedLimit o R (fun j x => (F j x,G j x)) (fun x => (f x,g x)) := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  obtain ⟨T,hT,hG⟩ := k.bounded
  refine ⟨fun j => (h.cont j).prodMk (k.cont j), ⟨S ×ˢ T,hS.prod hT,?_⟩,?_⟩
  · filter_upwards [hF,hG] with j hj kj x hx using ⟨hj hx, kj hx⟩
  · filter_upwards [h.limit,k.limit] with x hx hy using hx.prodMk_nhds hy

variable [ProperSpace X]

theorem fixed (hf : ContinuousOn f (closedBall o R)) :
    BoundedLimit o R (fun _ => f) f :=
  ⟨fun _ => hf, ⟨_,(isCompact_closedBall o R).image_of_continuousOn hf,
    Eventually.of_forall fun _ _ hx => mem_image_of_mem _ hx⟩,
    Eventually.of_forall fun _ => tendsto_const_nhds⟩

variable [BorelSpace X]

omit [ProperSpace X] in
theorem congr {G : ℕ → X → V} {g : X → V} (h : BoundedLimit o R F f)
    (hFG : ∀ j, EqOn (F j) (G j) (closedBall o R)) (hfg : EqOn f g (closedBall o R)) :
    BoundedLimit o R G g := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  refine ⟨fun j => (h.cont j).congr (hFG j).symm, ⟨S,hS,?_⟩,?_⟩
  · filter_upwards [hF] with j hj x hx
    rw [← hFG j hx]
    exact hj hx
  filter_upwards [h.limit,ae_restrict_mem measurableSet_ball] with x hx hmem
  have hc := ball_subset_closedBall hmem
  rw [← hfg hc]
  exact hx.congr fun j => hFG j hc

theorem uniform [ProperSpace V] (h : TendstoUniformlyOn F f atTop (closedBall o R))
    (hc : ∀ j, ContinuousOn (F j) (closedBall o R)) (hf : ContinuousOn f (closedBall o R)) :
    BoundedLimit o R F f := by
  refine ⟨hc, ?_, ae_restrict_of_forall_mem measurableSet_ball fun _ hx =>
    h.tendsto_at (ball_subset_closedBall hx)⟩
  let S := f '' closedBall o R
  have hs : IsCompact S := (isCompact_closedBall o R).image_of_continuousOn hf
  refine ⟨cthickening 1 S, hs.cthickening, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with j hj x hx
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨f x,mem_image_of_mem _ hx,by rw [dist_comm]; exact hj x hx⟩)

theorem measurable (h : BoundedLimit o R F f) :
    AEStronglyMeasurable f (volume.restrict (ball o R)) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => ((h.cont j).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    h.limit

end BoundedLimit
end

namespace BoundedLimit

variable {X V : Type*} [MetricSpace X] [MeasureSpace X] [ProperSpace X] [BorelSpace X]
  [IsLocallyFiniteMeasure (volume : Measure X)] [NormedAddCommGroup V]
  {o : X} {R : ℝ} {F : ℕ → X → V} {f : X → V}
local notation "μ" => volume.restrict (ball o R)

omit [IsLocallyFiniteMeasure (volume : Measure X)] [ProperSpace X] in
private theorem bound (h : BoundedLimit o R F f) :
    ∃ B : ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ B) ∧ (∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖F j x‖ ≤ B) := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : V => z) S from continuousOn_id)
  refine ⟨B,?_,?_⟩
  · filter_upwards [h.limit,ae_restrict_mem measurableSet_ball] with x hx hx'
    exact hB _ (hS.isClosed.mem_of_tendsto hx
      (hF.mono fun _ hj => hj (ball_subset_closedBall hx')))
  filter_upwards [hF] with j hj
  exact ae_restrict_of_forall_mem measurableSet_ball fun _ hx =>
    hB _ (hj (ball_subset_closedBall hx))

theorem memLp (h : BoundedLimit o R F f) (p : ℝ≥0∞) : MemLp f p μ := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨B,hB,_⟩ := h.bound
  exact MemLp.of_bound h.measurable B hB

theorem memLp_seq (h : BoundedLimit o R F f) (p : ℝ≥0∞) (j : ℕ) : MemLp (F j) p μ := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨B,hB⟩ := (isCompact_closedBall o R).exists_bound_of_continuousOn (h.cont j)
  apply MemLp.of_bound
    (((h.cont j).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) B
  exact ae_restrict_of_forall_mem measurableSet_ball fun x hx => hB x (ball_subset_closedBall hx)

/-- Strong convergence in all finite exponents for fields valued in a normed group. -/
theorem tendsto_eLpNorm (h : BoundedLimit o R F f) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun x => F j x - f x) p μ) atTop (𝓝 0) := by
  by_cases h0 : p = 0
  · simp [h0]
  have hq := ENNReal.toReal_pos h0 hp
  obtain ⟨B,hf,hF⟩ := h.bound
  have ha : Tendsto (fun j => ∫⁻ x, ‖F j x - f x‖ₑ ^ p.toReal ∂μ)
      atTop (𝓝 (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun _ => (ENNReal.ofReal (B+B)) ^ p.toReal) ?_ ?_ ?_ ?_
    · filter_upwards with j
      exact ((h.memLp_seq p j).1.sub h.measurable).enorm.pow_const _
    · filter_upwards [hF] with j hj
      filter_upwards [hj,hf] with x hx hy
      apply ENNReal.rpow_le_rpow _ hq.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add hx hy))
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
        measure_ball_lt_top.ne
    · filter_upwards [h.limit] with x hx
      simpa only [sub_self,enorm_zero,ENNReal.zero_rpow_of_pos hq] using
        ((hx.sub (tendsto_const_nhds (x := f x))).enorm.ennrpow_const p.toReal)
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp]
  simpa only [lintegral_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] using
    ha.ennrpow_const (1 / p.toReal)

theorem integral_norm_sub (h : BoundedLimit o R F f) :
    Tendsto (fun j => ∫ x in ball o R, ‖F j x - f x‖) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (h.tendsto_eLpNorm 1 ENNReal.one_ne_top)
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr fun j => ?_
  exact ((congrArg ENNReal.toReal eLpNorm_one_eq_lintegral_enorm).trans
    (integral_norm_eq_lintegral_enorm ((h.memLp_seq 1 j).1.sub h.measurable)).symm)

/-- Convergence of the integrated fluxes follows from strong L¹
convergence, also for products and continuous matrix operations. -/
theorem integral {G : ℕ → X → ℝ} {g : X → ℝ} (h : BoundedLimit o R G g) :
    Tendsto (fun j => ∫ x in ball o R, G j x) atTop (𝓝 (∫ x in ball o R, g x)) :=
  tendsto_integral_of_L1' g h.measurable
    (Eventually.of_forall fun j => memLp_one_iff_integrable.mp (h.memLp_seq 1 j))
    (h.tendsto_eLpNorm 1 ENNReal.one_ne_top)

end BoundedLimit
end PDEWeak.Rough
