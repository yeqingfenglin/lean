import CheegerColding.VagueLimit

/-!
# Portmanteau bounds for locally finite measures

Compactly supported Urysohn tests separate a compact set from the
complement of an open neighborhood. The estimates are local and allow
infinite total mass.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.VagueLimit

open CompactlySupported

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K U : Set Y}

theorem exists_cutoff (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ f : C_c(Y,ℝ), ∀ μ : Measure Y, IsFiniteMeasureOnCompacts μ →
      μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) ∧ ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ U := by
  obtain ⟨g,hgK,hgU,hgc,hg⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hs)
  let f : C_c(Y,ℝ) := ⟨g,hgc⟩
  refine ⟨f,?_⟩
  intro μ hμ
  rw [ofReal_integral_eq_lintegral_ofReal f.integrable
    (Eventually.of_forall fun x => (hg x).1)]
  constructor
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,Pi.one_apply]
      change 1 ≤ ENNReal.ofReal (g x)
      simp [hgK hx]
    · rw [indicator_of_notMem hx]
      exact bot_le
  · rw [← lintegral_indicator_one hU.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,Pi.one_apply]
      exact (ENNReal.ofReal_le_ofReal (hg x).2).trans_eq ENNReal.ofReal_one
    · rw [indicator_of_notMem hx]
      change ENNReal.ofReal (g x) ≤ 0
      simp [hgU (show x ∈ Uᶜ from hx)]

variable {ν : ℕ → Measure Y} [∀ i, IsFiniteMeasureOnCompacts (ν i)]
  {μ : Measure Y} [μ.Regular] (h : VagueLimit ν μ)
include h

theorem eventually_lt_open (hU : IsOpen U) {c : ℝ≥0∞} (hc : c < μ U) :
    ∀ᶠ i in atTop, c < ν i U := by
  rw [hU.measure_eq_iSup_isCompact μ] at hc
  obtain ⟨K,hc⟩ := lt_iSup_iff.mp hc
  obtain ⟨hs,hc⟩ := lt_iSup_iff.mp hc
  obtain ⟨hK,hc⟩ := lt_iSup_iff.mp hc
  obtain ⟨f,hf⟩ := exists_cutoff hK hU hs
  filter_upwards [(ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h f)).eventually
    (lt_mem_nhds (hc.trans_le (hf μ inferInstance).1))] with i hi
  exact hi.trans_le (hf (ν i) inferInstance).2

theorem eventually_compact_lt (hK : IsCompact K) {c : ℝ≥0∞} (hc : μ K < c) :
    ∀ᶠ i in atTop, ν i K < c := by
  obtain ⟨U,hs,hU,hu⟩ := K.exists_isOpen_lt_of_lt c hc
  obtain ⟨f,hf⟩ := exists_cutoff hK hU hs
  filter_upwards [(ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h f)).eventually
    (gt_mem_nhds ((hf μ inferInstance).2.trans_lt hu))] with i hi
  exact (hf (ν i) inferInstance).1.trans_lt hi

theorem eventually_real_le_open (hU : IsOpen U) (hfin : μ U ≠ ⊤) {ε : ℝ} (he : 0 < ε)
    (hν : ∀ᶠ i in atTop, ν i U ≠ ⊤) :
    ∀ᶠ i in atTop, μ.real U - ε ≤ (ν i).real U := by
  by_cases h₀ : 0 < μ.real U - ε
  · have ht : ENNReal.ofReal (μ.real U - ε) < μ U :=
      (ENNReal.ofReal_lt_ofReal_iff (h₀.trans (sub_lt_self _ he))).mpr
        (sub_lt_self _ he) |>.trans_eq (ENNReal.ofReal_toReal hfin)
    filter_upwards [h.eventually_lt_open hU ht,hν] with i hi hi'
    have hb := ENNReal.toReal_mono hi' hi.le
    rw [ENNReal.toReal_ofReal h₀.le] at hb
    exact hb
  · exact Eventually.of_forall fun _ => (le_of_not_gt h₀).trans measureReal_nonneg

theorem eventually_real_compact_le (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, (ν i).real K ≤ μ.real K + ε := by
  have ht : μ K < ENNReal.ofReal (μ.real K + ε) := by
    have ha := ENNReal.ofReal_lt_ofReal_iff (show 0 < μ.real K + ε by positivity) |>.mpr
      (lt_add_of_pos_right (μ.real K) he)
    rwa [Measure.real,ENNReal.ofReal_toReal hK.measure_lt_top.ne] at ha
  filter_upwards [h.eventually_compact_lt hK ht] with i hi
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi.le
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  exact hb

end CheegerColding.VagueLimit
