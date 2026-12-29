import CheegerColding.SlopeBad
import Mathlib.Tactic.Linarith

/-!
# Controlling three-pole relations by the first differences of the errors
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MetricSpace X] {o a b d : X} {c R r ε : ℝ} {u v w : X → ℝ}

def poleRelation (a b d : X) (c : ℝ) (x : X) := dist x a + dist x b - c * dist x d

theorem continuous_poleRelation : Continuous (poleRelation a b d c) := by
  unfold poleRelation
  fun_prop

theorem slopeBad_subset_three (hc : 0 ≤ c) (hc' : c ≤ 2)
    (h : ∀ x ∈ ball o R, ∀ y, dist x y < r →
      |(u x + v x - c * w x) - (u y + v y - c * w y)| ≤ ε * dist x y) :
    slopeBad o R r (5*ε) 0 (poleRelation a b d c) ⊆
      slopeBad o R r ε 0 (fun x => u x + dist x a) ∪
      slopeBad o R r ε 0 (fun x => v x + dist x b) ∪
      slopeBad o R r ε 0 (fun x => w x + dist x d) := by
  rintro x ⟨hx,y,hy,he⟩
  by_contra hn
  simp only [mem_union,not_or] at hn
  have haux (F : X → ℝ) (ht : x ∉ slopeBad o R r ε 0 F) : |F x - F y| ≤ ε * dist x y := by
    by_contra! h'
    exact ht ⟨hx,y,hy,by rwa [add_zero]⟩
  have h₁ := abs_le.mp (haux _ hn.1.1)
  have h₂ := abs_le.mp (haux _ hn.1.2)
  have h₃ := haux _ hn.2
  have h₄ := mul_le_mul hc' h₃ (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg hc,← abs_mul] at h₄
  have h₅ := abs_le.mp (h x hx y hy)
  unfold poleRelation at he
  rw [add_zero,lt_abs] at he
  rcases he with he|he <;>
    linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2,(abs_le.mp h₄).1,(abs_le.mp h₄).2,h₅.1,h₅.2]

end CheegerColding
