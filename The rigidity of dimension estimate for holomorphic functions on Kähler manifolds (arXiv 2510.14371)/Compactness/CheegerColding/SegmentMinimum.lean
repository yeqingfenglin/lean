import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# The minimum integrand for a segment inequality

At a prescribed time we take the infimum over all admissible intermediate
points. This avoids choosing geodesics measurably. An empty fiber gives
infinity. Properness makes the infimum lower semicontinuous for lower semicontinuous
nonnegative extended-real data.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric Set
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Infimum over the fiber of possible points at fraction `t` along
a minimizing segment, with value infinity on an empty fiber. -/
def segmentMinimum (f : X → ℝ≥0∞) (x y : X) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (z : X) (_ : dist x z = t * dist x y) (_ : dist z y = (1-t) * dist x y), f z

theorem segmentMinimum_le (f : X → ℝ≥0∞) {x y z : X} {t : ℝ}
    (h₁ : dist x z = t * dist x y) (h₂ : dist z y = (1-t) * dist x y) :
    segmentMinimum f x y t ≤ f z :=
  iInf_le_of_le z (iInf_le_of_le h₁ (iInf_le_of_le h₂ le_rfl))

theorem segmentMinimum_swap (f : X → ℝ≥0∞) (x y : X) (t : ℝ) :
    segmentMinimum f x y t = segmentMinimum f y x (1-t) := by
  apply le_antisymm
  · refine le_iInf fun z => le_iInf fun h₁ => le_iInf fun h₂ => ?_
    rw [dist_comm z x, dist_comm y x, sub_sub_cancel] at h₂
    rw [dist_comm y z, dist_comm y x] at h₁
    exact segmentMinimum_le f h₂ h₁
  · refine le_iInf fun z => le_iInf fun h₁ => le_iInf fun h₂ => ?_
    apply segmentMinimum_le f (z := z)
    · rw [dist_comm y z, dist_comm y x, h₂]
    · rw [dist_comm z x, dist_comm y x, sub_sub_cancel, h₁]

theorem segmentMinimum_eq (f : X → ℝ≥0∞) {x y z : X} {t : ℝ}
    (h₁ : dist x z = t * dist x y) (h₂ : dist z y = (1-t) * dist x y)
    (huniq : ∀ z w : X, dist x z = t * dist x y → dist z y = (1-t) * dist x y →
      dist x w = t * dist x y → dist w y = (1-t) * dist x y → z = w) :
    segmentMinimum f x y t = f z := by
  refine le_antisymm (segmentMinimum_le f h₁ h₂) ?_
  refine le_iInf fun w => le_iInf fun hw₁ => le_iInf fun hw₂ => ?_
  exact (congrArg f (huniq z w h₁ h₂ hw₁ hw₂)).le

variable [ProperSpace X] {f : X → ℝ≥0∞}

/-- A bounded sequence of endpoints and times gives a bounded sequence
of intermediate points. Passing to a convergent subsequence shows that
the sublevel sets of the infimum are closed. -/
theorem lowerSemicontinuous_segmentMinimum_of_lowerSemicontinuous (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun a : (X × X) × ℝ => segmentMinimum f a.1.1 a.1.2 a.2) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply IsSeqClosed.isClosed
  intro a p ha hp
  change segmentMinimum f p.1.1 p.1.2 p.2 ≤ c
  by_contra! hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hsel (k : ℕ) : ∃ z : X,
      dist (a k).1.1 z = (a k).2 * dist (a k).1.1 (a k).1.2 ∧
      dist z (a k).1.2 = (1-(a k).2) * dist (a k).1.1 (a k).1.2 ∧ f z < d := by
    have h : segmentMinimum f (a k).1.1 (a k).1.2 (a k).2 < d :=
      lt_of_le_of_lt (ha k) hcd
    simp only [segmentMinimum, iInf_lt_iff] at h
    obtain ⟨z, hz₁, hz₂, hz⟩ := h
    exact ⟨z, hz₁, hz₂, hz⟩
  choose z hz₁ hz₂ hz using hsel
  have hx := hp.fst_nhds.fst_nhds
  have hy := hp.fst_nhds.snd_nhds
  have ht := hp.snd_nhds
  have hd₁ := ht.mul (hx.dist hy)
  have hd₂ := (ht.const_sub 1).mul (hx.dist hy)
  let R := p.2 * dist p.1.1 p.1.2 + 2
  have hb : ∀ᶠ k in atTop, z k ∈ closedBall p.1.1 R := by
    filter_upwards [Metric.tendsto_nhds.mp hx 1 zero_lt_one,
      hd₁.eventually (eventually_lt_nhds (lt_add_one _))] with k hk hk'
    rw [mem_closedBall]
    apply (dist_triangle (z k) (a k).1.1 p.1.1).trans
    rw [dist_comm (z k), hz₁ k]
    unfold R
    linarith only [hk, hk']
  obtain ⟨w, _, φ, hφ, hw⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  have h₁ : dist p.1.1 w = p.2 * dist p.1.1 p.1.2 :=
    tendsto_nhds_unique (((hx.comp hφ.tendsto_atTop).dist hw).congr'
      (Eventually.of_forall fun k => hz₁ (φ k))) (hd₁.comp hφ.tendsto_atTop)
  have h₂ : dist w p.1.2 = (1-p.2) * dist p.1.1 p.1.2 :=
    tendsto_nhds_unique ((hw.dist (hy.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun k => hz₂ (φ k))) (hd₂.comp hφ.tendsto_atTop)
  have hfw : d < f w := hd.trans_le (segmentMinimum_le f h₁ h₂)
  obtain ⟨k,hk⟩ := (hw.eventually (hf w d hfw)).exists
  exact hk.not_ge (hz (φ k)).le

theorem measurable_segmentMinimum_of_lowerSemicontinuous [MeasurableSpace X] [BorelSpace X] (hf : LowerSemicontinuous f) :
    Measurable (fun a : (X × X) × ℝ => segmentMinimum f a.1.1 a.1.2 a.2) :=
  (lowerSemicontinuous_segmentMinimum_of_lowerSemicontinuous hf).measurable

theorem lowerSemicontinuous_segmentMinimum (hf : Continuous f) :
    LowerSemicontinuous (fun a : (X × X) × ℝ => segmentMinimum f a.1.1 a.1.2 a.2) :=
  lowerSemicontinuous_segmentMinimum_of_lowerSemicontinuous hf.lowerSemicontinuous

theorem measurable_segmentMinimum [MeasurableSpace X] [BorelSpace X] (hf : Continuous f) :
    Measurable (fun a : (X × X) × ℝ => segmentMinimum f a.1.1 a.1.2 a.2) :=
  (lowerSemicontinuous_segmentMinimum hf).measurable

end CheegerColding
