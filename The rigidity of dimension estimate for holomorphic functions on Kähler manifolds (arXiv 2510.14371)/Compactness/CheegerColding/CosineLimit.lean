import CheegerColding.ConeVariation
import Mathlib.Analysis.Real.Sqrt

/-!
# Passing the two cosine estimates to the limit

One test point lies on the desired limit segment. Its predicted
squared distance tends to zero. This determines the interpolation
point and then the second test gives the required formula.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

section

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {a b u v : ∀ i, X i}

theorem tendsto_dist_perturb {d : ℝ}
    (h : Tendsto (fun i => dist (a i) (b i)) atTop (𝓝 d))
    (ha : Tendsto (fun i => dist (u i) (a i)) atTop (𝓝 0))
    (hb : Tendsto (fun i => dist (v i) (b i)) atTop (𝓝 0)) :
    Tendsto (fun i => dist (u i) (v i)) atTop (𝓝 d) := by
  have h₁ := (h.sub ha).sub hb
  have h₂ := (h.add ha).add hb
  simp only [sub_zero,add_zero] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
  · intro i
    dsimp only
    linarith only [dist_triangle (a i) (u i) (b i),dist_triangle (u i) (v i) (b i),
      dist_comm (a i) (u i)]
  · intro i
    dsimp only
    linarith only [dist_triangle (u i) (a i) (v i),dist_triangle (a i) (b i) (v i),
      dist_comm (v i) (b i)]

theorem tendsto_dist_zero_of_sq
    (h : Tendsto (fun i => dist (a i) (b i)^2) atTop (𝓝 0)) :
    Tendsto (fun i => dist (a i) (b i)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using h.sqrt

end

theorem tendsto_coneChord {D B Q E U : ℕ → ℝ} {d b q s : ℝ}
    (hs : 0 < s) (hd : Tendsto D atTop (𝓝 d)) (hb : Tendsto B atTop (𝓝 b))
    (hq : Tendsto Q atTop (𝓝 q)) (he : Tendsto E atTop (𝓝 0))
    (hu : ∀ i, s * |U i - coneChord s (D i) (B i) (Q i)| ≤ E i) :
    Tendsto U atTop (𝓝 (coneChord s d b q)) := by
  have hc := (((hb.pow 2).const_mul (1-s)).add ((hq.pow 2).const_mul s)).sub
    ((hd.pow 2).const_mul (s*(1-s)))
  have ht := he.div_const s
  rw [zero_div] at ht
  have h₁ := hc.sub ht
  have h₂ := hc.add ht
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have h (i) := abs_le.mp ((le_div_iff₀' hs).mpr (hu i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
  · intro i
    specialize h i
    unfold coneChord at h
    dsimp only
    linarith only [h.1]
  · intro i
    specialize h i
    unfold coneChord at h
    dsimp only
    linarith only [h.2]

theorem coneChord_on_segment (s d : ℝ) : coneChord s d (s*d) ((1-s)*d) = 0 := by
  unfold coneChord
  ring

end CheegerColding