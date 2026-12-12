import InteriorCMA.Weighted
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Module

/-!
# The quadratic contact construction in Propositions 3.1 and 4.1

We use the unnormalised test function, so its comparison is against
`(1+A) u`. No differentiability of u is used at the contact point.
-/
set_option autoImplicit false
open Metric Set
open scoped ComplexOrder MatrixOrder

namespace InteriorCMA

abbrev Herm (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {E : Type*} [MetricSpace E]

noncomputable def error (u : E → ℝ) (G : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  G t x - u x

noncomputable def barrier (G : ℝ → E → ℝ) (t h A b c : ℝ) (p z : E) : ℝ :=
  G t z + A * G h z - b * dist z p ^ 2 - c

/-- A lower test as in (4.5), including the value inequality (4.4). -/
theorem exists_contact [ProperSpace E] {u : E → ℝ} {G : ℝ → E → ℝ}
    {t h A θ M r : ℝ} {p : E} (hr : 0 < r) (hM : 0 < M) (hθ : θ < 1)
    (hc : ContinuousOn (error u G t) (closedBall p r))
    (hd : ContinuousOn (error u G h) (closedBall p r))
    (htp : 0 ≤ error u G t p) (hhp : 0 ≤ A * error u G h p)
    (hMt : ∀ z ∈ closedBall p r, error u G t z ≤ M)
    (hMh : ∀ z ∈ closedBall p r, A * error u G h z ≤ θ*M) :
    ∃ x ∈ ball p r, ∃ c : ℝ,
      error u G t p ≤ error u G t x + θ*M ∧
      barrier G t h A (2*M/r^2) c p x = (1+A) * u x ∧
      ∀ z ∈ closedBall p r, barrier G t h A (2*M/r^2) c p z ≤ (1+A) * u z := by
  let F (z : E) := error u G t z + A * error u G h z - (2*M/r^2)*dist z p ^ 2
  have hcont : ContinuousOn F (closedBall p r) :=
    (hc.add (continuousOn_const.mul hd)).sub
      (continuousOn_const.mul ((continuous_id.dist continuous_const).pow 2).continuousOn)
  have hp : p ∈ closedBall p r := mem_closedBall_self hr.le
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨p,hp⟩ hcont
  have hpx : error u G t p ≤ F x := by
    apply le_trans _ (hmax hp)
    simp only [F, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact le_add_of_nonneg_right hhp
  have hx' : x ∈ ball p r := by
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hx)
    intro heq
    have hbound := mul_lt_mul_of_pos_right hθ hM
    unfold F at hpx
    rw [heq, div_mul_cancel₀ _ (by positivity : r ^ 2 ≠ 0)] at hpx
    linarith [hMt x hx, hMh x hx]
  refine ⟨x, hx', F x, ?_, ?_, ?_⟩
  · unfold F at hpx
    linarith [hMh x hx, show 0 ≤ (2*M/r^2)*dist x p ^ 2 by positivity]
  · unfold barrier F error
    ring
  · intro z hz
    have hh : F z ≤ F x := hmax hz
    unfold F error at hh
    unfold barrier F error
    linarith

/-- The Green estimates used in Sections 3 and 4. `β=2` encodes the
quadratic error of (2.3). K is enlarged to also dominate the density. -/
structure ScaleEstimates (n : ℕ) (o : E) (u f : E → ℝ)
    (G : ℝ → E → ℝ) (H : ℝ → E → Herm n) (δ β K κ m : ℝ) : Prop where
  cont : ∀ s, 0 < s → s ≤ 1/2 → ContinuousOn (error u G s) (closedBall o 1)
  density : ∀ z ∈ closedBall o 1, f z ≤ K
  point : ∀ s, 0 < s → s ≤ 1/2 → ∀ z ∈ closedBall o 1,
    0 ≤ error u G s z ∧ error u G s z ≤ K * s^(2-δ) ∧
    (H s z).PosDef ∧ m ≤ (H s z).det.re ∧
    f z - K * s^β ≤ (H s z).det.re ∧
    (H s z - (κ * s^(((n:ℝ)-1)*δ)) • (1 : Herm n)).PosSemidef ∧
    (H s z).trace.re ≤ (n:ℝ) * K * s^(-δ) ∧
    error u G s z ≤ s^2 / (n:ℝ) * (H s z).trace.re

/-- Restriction of the lower-test comparison principle to the smooth
tests needed here. This hypothesis is separate from the scale estimates. -/
def LowerComparison {n : ℕ} (o : E) (u f : E → ℝ) (G : ℝ → E → ℝ)
    (H : ℝ → E → Herm n) : Prop :=
  ∀ p r, 0 < r → closedBall p r ⊆ ball o 1 → ∀ x ∈ ball p r,
  ∀ t h A b c : ℝ, 0 < t → t ≤ 1/2 → 0 < h → h ≤ 1/2 → 0 < A →
  barrier G t h A b c p x = (1+A) * u x →
  (∀ z ∈ closedBall p r, barrier G t h A b c p z ≤ (1+A) * u z) →
  (H t x + A • H h x - b • (1 : Herm n)).PosDef →
  (H t x + A • H h x - b • (1 : Herm n)).det.re ≤ (1+A)^n * f x

/-- Subtracting the quadratic penalty leaves half the second Hessian. -/
theorem barrier_slack {n : ℕ} {T H : Herm n} {A b d : ℝ}
    (hH : (H - d • (1 : Herm n)).PosSemidef) (hA : 0 ≤ A)
    (hbd : b ≤ (A/2)*d) :
    ∃ R : Herm n, R.PosSemidef ∧ T + A • H - b • (1 : Herm n) =
      (T + (A/2) • H) + R := by
  refine ⟨(A/2) • (H - d • (1 : Herm n)) + (A/2*d-b) • (1 : Herm n),
    (hH.smul (by positivity : 0 ≤ A/2)).add (Matrix.PosSemidef.one.smul
      (sub_nonneg.mpr hbd)), ?_⟩
  module

/-- The determinant deficit is linear in A once the density error
has been absorbed by the amplitude. -/
theorem determinant_budget {n : ℕ} {A θ K f D L e : ℝ}
    (hθ : 0 < θ) (hK : 0 < K) (hA : 0 < A) (hA1 : A ≤ 1)
    (he : θ * e ≤ A) (hf : f ≤ K) (hl : f - K*e ≤ D)
    (hu : L ≤ (1+A)^n * f) :
    L ≤ D + (K * ((n:ℝ) * 2^(n-1) + θ⁻¹)) * A := by
  have hpow : (1+A)^n - 1 ≤ A * (n:ℝ) * 2^(n-1) := by
    have hh := abs_pow_sub_pow_le (1+A) 1 n
    rw [one_pow, add_sub_cancel_left, abs_of_pos hA, abs_one,
      abs_of_pos (by positivity : 0 < 1+A), max_eq_left (by linarith : 1 ≤ 1+A)] at hh
    apply (le_abs_self _).trans (hh.trans _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hn : 0 ≤ (1+A)^n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hb := mul_le_mul_of_nonneg_left hf hn
  have h1 := mul_le_mul_of_nonneg_right hpow hK.le
  have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hθ).mpr
    (show e*θ ≤ A by linarith)) hK.le
  rw [div_eq_mul_inv] at h2
  linarith

end InteriorCMA
