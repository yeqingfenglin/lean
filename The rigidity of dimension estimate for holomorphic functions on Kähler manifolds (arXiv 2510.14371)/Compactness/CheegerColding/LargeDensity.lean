import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform density at the expense of passing to a subset

Given pointwise positive limits and a strict Hausdorff dimension
lower bound, a single positive density level works for all
tolerances. The subset and the upper scale can depend on tolerance.
Only countable stability of Hausdorff dimension is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {A : Set Y} {d : ℝ≥0∞}

theorem large_piece_of_cover {ι : Type*} [Countable ι] (hA : d < dimH A)
    {S : ι → Set Y} (hc : A ⊆ ⋃ i, S i) : ∃ i, d < dimH (A ∩ S i) := by
  by_contra! h
  have he : A = ⋃ i, A ∩ S i := by rw [← inter_iUnion,inter_eq_self_of_subset_left hc]
  exact hA.not_ge (by rw [he,dimH_iUnion]; exact iSup_le h)

def uniformLevel (f : Y → ℝ → ℝ) (c ε R : ℝ) : Set Y :=
  {x | ∀ r : ℝ, 0 < r → r ≤ R → |f x r - c| ≤ ε}

theorem large_uniform_level (hA : d < dimH A) {f : Y → ℝ → ℝ}
    (h : ∀ x ∈ A, ∃ c : ℝ, 0 < c ∧ Tendsto (f x) (𝓝[>] 0) (𝓝 c)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      d < dimH (A ∩ uniformLevel f c ε R) := by
  by_contra! hn
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < t n := by unfold t; positivity
  let S (i : ℚ × ℕ × ℕ) := uniformLevel f i.1 (t i.2.1) (t i.2.2)
  let I := {i : ℚ × ℕ × ℕ // dimH (A ∩ S i) ≤ d}
  have hcov : A ⊆ ⋃ i : I, S i.val := by
    intro x hx
    obtain ⟨c,hc,hx'⟩ := h x hx
    obtain ⟨ε,hε,hsmall⟩ := hn c hc
    obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right c (half_pos (hp i)))
    obtain ⟨δ,hδ,hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hx' _ (half_pos (hp i))
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    have hsub : S (q,i,j) ⊆ uniformLevel f c ε (t j) := by
      intro y hy r hr hr'
      have h₁ : |f y r - (q:ℝ)| ≤ t i := hy r hr hr'
      rw [abs_le] at h₁ ⊢
      constructor <;> linarith only [h₁,hq,hq',hi,hε]
    have hs : dimH (A ∩ S (q,i,j)) ≤ d :=
      (dimH_mono (inter_subset_inter_right _ hsub)).trans (hsmall _ (hp j))
    refine mem_iUnion.mpr ⟨⟨(q,i,j),hs⟩,?_⟩
    intro r hr hr'
    have hy := hnear (show r ∈ Ioi (0:ℝ) from hr) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hr]
      exact lt_of_le_of_lt hr' hj)
    change |f x r - (q:ℝ)| ≤ t i
    rw [Real.dist_eq,abs_lt] at hy
    rw [abs_le]
    constructor <;> linarith only [hy,hq,hq',hp i]
  obtain ⟨i,hi⟩ := large_piece_of_cover hA hcov
  exact hi.not_ge i.property

end CheegerColding