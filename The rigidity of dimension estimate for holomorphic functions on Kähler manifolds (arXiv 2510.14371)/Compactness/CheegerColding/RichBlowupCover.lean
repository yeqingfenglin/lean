import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite covers of compact sets for arbitrary positive Hausdorff exponents

This is the real-exponent variant of the covering argument in `NullCover`.
The extra cost of replacing each set by an open ball is summable, even for
singletons or empty sets.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open Measure

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {S : Set Y} {s : ℝ} {T ε : ℝ}

private theorem null_diameter_cover_real (hs : 0 < s) (h : μH[s] S = 0)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℕ → Set Y, S ⊆ ⋃ i, t i ∧ (∀ i, ediam (t i) ≤ a) ∧
      (∑' i, ediam (t i)^s) < b := by
  have hh := h.trans_lt hb
  rw [hausdorffMeasure_apply] at hh
  have hh' := (le_iSup₂ a ha).trans_lt hh
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp hh'
  obtain ⟨hS,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨ha',ht⟩ := iInf_lt_iff.mp ht
  refine ⟨t,hS,ha',lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) ht⟩
  rcases (t i).eq_empty_or_nonempty with h'|h'
  · simp [h',ENNReal.zero_rpow_of_pos hs]
  exact le_iSup_of_le h' le_rfl

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem diam_ball_expand_real (hs : 0 < s) (hT : 0 < T) (x₀ : Y)
    {d : ℝ≥0∞} (hd : 0 < d) (t : Set Y) (ht : ediam t ≤ ENNReal.ofReal (T/2)) :
    ∃ z : Y, ∃ r : ℝ, 0 < r ∧ r < T ∧ t ⊆ ball z r ∧
      ENNReal.ofReal (r^s) ≤ ediam t ^ s + d := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  let a := (ediam t).toReal
  have ha : a < T := (ENNReal.toReal_le_of_le_ofReal (by positivity) ht).trans_lt (by linarith)
  have ht' : Tendsto ENNReal.ofReal (𝓝[>] a) (𝓝 (ediam t)) := by
    have h' := ENNReal.continuous_ofReal.continuousAt (x := a)
    rw [ContinuousAt,show ENNReal.ofReal a = ediam t from ENNReal.ofReal_toReal hf] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hp : ediam t^s < ediam t^s + d := ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg hs.le hf) hd.ne'
  obtain ⟨r,hr,hR,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] a, a < r from self_mem_nhdsWithin).and
    ((eventually_lt_nhds ha |>.filter_mono nhdsWithin_le_nhds).and
      ((ht'.ennrpow_const s).eventually (gt_mem_nhds hp)))).exists
  have hr' := ENNReal.toReal_nonneg.trans_lt hr
  have hx : ∃ z : Y, t ⊆ ball z r := by
    rcases t.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact ⟨x₀,empty_subset _⟩
    exact ⟨z,fun y hy => mem_ball.mpr ((dist_le_diam_of_mem' hf hy hz).trans_lt hr)⟩
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,r,hr',hR,hz,by rw [← ENNReal.ofReal_rpow_of_pos hr']; exact h.le⟩

/-- Finite open-ball covers with arbitrarily small sum of real powers. -/
theorem compact_null_cover_real (hS : IsCompact S) (hn : S.Nonempty)
    (hd : 0 < s) (h : μH[s] S = 0) (hT : 0 < T) (hε : 0 < ε) :
    ∃ (I : Finset ℕ) (z : ℕ → Y) (r : ℕ → ℝ), (∀ i, 0 < r i ∧ r i < T) ∧
      S ⊆ ⋃ i ∈ I, ball (z i) (r i) ∧ (∑ i ∈ I, (r i)^s) < ε := by
  have hp : 0 < ENNReal.ofReal ε / 2 := ENNReal.half_pos (by positivity)
  obtain ⟨t,ht,hdiam,ht'⟩ := null_diameter_cover_real hd h
    (by positivity : 0 < ENNReal.ofReal (T/2)) hp
  obtain ⟨d,hd',hs⟩ := ENNReal.exists_pos_sum_of_countable' hp.ne' ℕ
  choose z r hr hR hz hc using fun i => diam_ball_expand_real hd hT hn.choose (hd' i) (t i) (hdiam i)
  have hu := ht.trans (iUnion_mono hz)
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover _ (fun _ => isOpen_ball) hu
  refine ⟨I,z,r,fun i => ⟨hr i,hR i⟩,hI,?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hr i).le _)]
  apply (ENNReal.sum_le_tsum I).trans_lt
  apply (ENNReal.tsum_le_tsum hc).trans_lt
  rw [ENNReal.tsum_add]
  exact (ENNReal.add_lt_add ht' hs).trans_eq (ENNReal.add_halves _)

end CheegerColding
