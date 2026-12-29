import CheegerColding.DistanceFrame
import CheegerColding.LimitLine

/-!
# A signed minimizing segment calibrated by distance to an extendible pole
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {z a : Y}

theorem InteriorTo.calibrated_segment (hz : InteriorTo a z) (hs : HasSegments Y) :
    ∃ (R : ℝ) (σ : ℝ → Y), 0 < R ∧ σ 0 = z ∧
      (∀ t ∈ Ioo (-R) R, dist z a - dist (σ t) a = t) ∧
      ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, dist (σ s) (σ t) = dist s t := by
  obtain ⟨ha,b,hb,h⟩ := hz
  obtain ⟨f,hf₀,hf₁,hf⟩ := hs.unit_speed z b
  obtain ⟨g,hg₀,hg₁,hg⟩ := hs.unit_speed z a
  let σ (s : ℝ) := if s ≤ 0 then f (-s) else g s
  let R := min (dist z b) (dist z a)
  have hp : 0 < R := lt_min (dist_pos.mpr hb.symm) (dist_pos.mpr ha)
  have hl (s) (hs : s ∈ Ioo (-R) R) (hs' : s ≤ 0) :
      -s ∈ Icc 0 (dist z b) :=
    ⟨neg_nonneg.mpr hs',(neg_le.mp hs.1.le).trans (min_le_left _ _)⟩
  have hr (s) (hs : s ∈ Ioo (-R) R) (hs' : ¬s ≤ 0) : s ∈ Icc 0 (dist z a) :=
    ⟨(not_le.mp hs').le,hs.2.le.trans (min_le_right _ _)⟩
  have hσ (s) (hs : s ∈ Ioo (-R) R) : dist z a - dist (σ s) a = s := by
    unfold σ
    split_ifs with hs'
    · have h₁ := hf (-s) (hl s hs hs') 0 ⟨le_rfl,dist_nonneg⟩
      have h₂ := hf (-s) (hl s hs hs') _ ⟨dist_nonneg,le_rfl⟩
      rw [hf₀,Real.dist_eq,sub_zero,abs_of_nonneg (neg_nonneg.mpr hs')] at h₁
      rw [hf₁,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hl s hs hs').2)] at h₂
      linarith only [h,h₁,h₂,dist_triangle (f (-s)) z a,dist_triangle a (f (-s)) b,
        dist_comm a (f (-s)),dist_comm a z]
    · have h₁ := hg s (hr s hs hs') _ ⟨dist_nonneg,le_rfl⟩
      rw [hg₁,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hr s hs hs').2)] at h₁
      linarith only [h₁]
  have h₀ : σ 0 = z := by simp [σ,hf₀]
  have hn (s) (hs : s ∈ Ioo (-R) R) : dist (σ s) z = |s| := by
    unfold σ
    split_ifs with hs'
    · simpa [hf₀,Real.dist_eq] using hf _ (hl s hs hs') 0 ⟨le_rfl,dist_nonneg⟩
    · simpa [hg₀,Real.dist_eq] using hg _ (hr s hs hs') 0 ⟨le_rfl,dist_nonneg⟩
  refine ⟨R,σ,hp,h₀,hσ,?_⟩
  intro s hs t ht
  apply le_antisymm
  · by_cases h' : s ≤ 0 ↔ t ≤ 0
    · unfold σ
      split_ifs with h₁ h₂ h₃
      · rw [hf _ (hl s hs h₁) _ (hl t ht h₂),dist_neg_neg]
      · exact (h₂ (h'.mp h₁)).elim
      · exact (h₁ (h'.mpr h₃)).elim
      · exact (hg _ (hr s hs h₁) _ (hr t ht h₃)).le
    apply (dist_triangle_right _ _ z).trans
    rw [hn s hs,hn t ht,Real.dist_eq]
    by_cases h₁ : s ≤ 0
    · have h₂ : 0 < t := lt_of_not_ge fun h₂ => h' (iff_of_true h₁ h₂)
      rw [abs_of_nonpos h₁,abs_of_pos h₂,abs_of_nonpos (by linarith : s-t ≤ 0)]
      linarith
    · have h₂ : t ≤ 0 := le_of_not_gt fun h₂ => h' (iff_of_false h₁ h₂.not_ge)
      rw [abs_of_pos (not_le.mp h₁),abs_of_nonpos h₂,abs_of_nonneg (by linarith : 0 ≤ s-t)]
      linarith
  · rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hσ s hs,hσ t ht,dist_triangle (σ s) (σ t) a,
      dist_triangle (σ t) (σ s) a,dist_comm (σ s) (σ t)]

end CheegerColding
