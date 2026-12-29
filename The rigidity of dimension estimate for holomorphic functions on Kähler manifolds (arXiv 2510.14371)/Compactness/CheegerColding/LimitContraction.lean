import CheegerColding.LiftRadial
import CheegerColding.RadialMeasure

/-!
# Measure contraction on a pointed measured limit

Open neighborhoods and compact upper bounds remove the need to
select a limiting geodesic or to assume that the radial images have
null boundary. The curvature correction tends to one at time one.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit o X p}
  [ProperSpace Y] [∀ i, ProperSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]
  {μ : Measure Y} {n : ℕ} {k : ℕ → ℝ} {K : ℝ}

theorem compact_neighborhood_measure [μ.Regular] {S : Set Y} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Y, IsOpen U ∧ S ⊆ U ∧ IsCompact (closure U) ∧
      μ.real (closure U) ≤ μ.real S + ε := by
  have ht : μ S < ENNReal.ofReal (μ.real S + ε) := by
    have ha := ENNReal.ofReal_lt_ofReal_iff (show 0 < μ.real S + ε by positivity) |>.mpr
      (lt_add_of_pos_right (μ.real S) hε)
    rwa [Measure.real,ENNReal.ofReal_toReal hS.measure_lt_top.ne] at ha
  obtain ⟨W,hs,hw,hm⟩ := S.exists_isOpen_lt_of_lt _ ht
  obtain ⟨U,hU,hsub,hcl,hc⟩ := exists_open_between_and_isCompact_closure hS hw hs
  exact ⟨U,hU,hsub,hc,ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono hcl).trans hm.le)⟩

/-- A compact-set formulation of measure contraction. -/
def CompactRadialComparison {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    (n : ℕ) (K : ℝ) (μ : Measure Y) : Prop :=
  ∀ p : Y, ∀ {R t : ℝ}, 0 < R → 0 < t → t ≤ 1 → ∀ {S : Set Y},
    IsCompact S → S ⊆ ball p R →
      μ.real S ≤ contractionFactor n K (R+1) t * μ.real (radialImage p t S)

theorem MeasuredLimit.radial_contraction (H : MeasuredLimit L ν μ)
    (hk : Tendsto k atTop (𝓝 K))
    (hb : ∀ᶠ i in atTop, HasRadialComparison n (k i) (ν i)) :
    CompactRadialComparison n K μ := by
  let _ := H.regular
  intro q R t hR ht ht₁ S hS hs
  let T := radialImage q t S
  let c := fun a => contractionFactor n a (R+1) t
  have hc : Continuous c := by unfold c contractionFactor; fun_prop
  have hT : IsCompact T := compact_radialImage q ht.le hS
  have happ (ε : ℝ) (hε : 0 < ε) : μ.real S - ε ≤ c K * (μ.real T + ε + ε) := by
    obtain ⟨U,hU,hsub,hcl,hmu⟩ := compact_neighborhood_measure (μ := μ) hT hε
    obtain ⟨V,hV,hsv,hvq,htransfer⟩ := H.inverse.lift_radial q hR ht ht₁ hS hs hU hsub
    have hfin : μ V ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hvq)
    have hl := H.vague.eventually_real_le_open hV hfin hε
      (Eventually.of_forall fun i => (measure_lt_top _ _).ne)
    have hu := H.vague.eventually_real_compact_le hcl hε
    apply ge_of_tendsto ((hc.continuousAt.tendsto.comp hk).mul_const (μ.real T + ε + ε))
    filter_upwards [htransfer,hb,hl,hu] with i hi hbi hli hui
    have hbound := hbi (L.sample i q) (show 0 < R+1 by positivity) ht ht₁
      (H.inverse.measurableSet_lift i hV.measurableSet)
      (H.inverse.measurableSet_lift i hU.measurableSet) hi.1 hi.2
    have hpush : H.inverse.push ν i V ≤ ENNReal.ofReal (c (k i)) * H.inverse.push ν i U := by
      rw [H.inverse.push_apply ν i hV.measurableSet,H.inverse.push_apply ν i hU.measurableSet]
      exact hbound
    have hcp : 0 < c (k i) := contractionFactor_pos _ _ _ ht
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_lt_top _ _).ne) hpush
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hcp.le] at hreal
    have h₁ := measureReal_mono (μ := μ) hsv hfin
    have h₂ := measureReal_mono (μ := H.inverse.push ν i) (subset_closure (s := U))
      (measure_lt_top _ _).ne
    exact ((sub_le_sub h₁ le_rfl).trans hli).trans (hreal.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (hui.trans (add_le_add hmu le_rfl))) hcp.le))
  have he : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun a : ℝ => μ.real S-a) (𝓝[>] 0) (𝓝 (μ.real S)) := by
    simpa using he.const_sub (μ.real S)
  have hu : Tendsto (fun a : ℝ => c K * (μ.real T+a+a)) (𝓝[>] 0) (𝓝 (c K * μ.real T)) := by
    simpa using ((he.const_add (μ.real T)).add he).const_mul (c K)
  exact le_of_tendsto_of_tendsto hl hu (Eventually.mono self_mem_nhdsWithin fun a ha => happ a ha)

end CheegerColding
