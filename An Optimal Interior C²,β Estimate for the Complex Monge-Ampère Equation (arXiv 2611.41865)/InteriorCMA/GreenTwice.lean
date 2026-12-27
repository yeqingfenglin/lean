import InteriorCMA.GreenRegularity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Local derivative bounds for two Green averages

Each averaging step has radius `t` and gains one derivative. A continuous
input bounded by `B` on the closed ball of radius `2*t` can be clipped at
any level above `B` without changing the double average near the centre.
Passing to the limit in this level gives the estimates on the exact ball.
-/
set_option autoImplicit false
open Metric Set MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace InteriorCMA.Regularity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E → ℝ} {x : E} {B t : ℝ}

def GG (u : E → ℝ) (t : ℝ) := G (G u t) t

theorem GG_two (hu : Continuous u) (ht : 0 < t) : ContDiff ℝ 2 (GG u t) :=
  G_two (G_one hu ht) ht

theorem G_congr_ball (h : EqOn u v (closedBall x t)) : G u t x = G v t x := by
  unfold G
  congr 1
  apply setIntegral_congr_fun (compact_region E t).measurableSet
  intro z hz
  have hn : ‖z.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.2
  have hm : x + z.1 • z.2 ∈ closedBall x t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hz.1.1]
    exact (mul_le_of_le_one_right hz.1.1 hn).trans hz.1.2
  exact congrArg (fun a : ℝ => z.1 • a) (h hm)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clip (hu : Continuous u) (hB : 0 ≤ B) :
    ∃ v : E → ℝ, Continuous v ∧ (∀ y, ‖v y‖ ≤ B) ∧ ∀ y, |u y| ≤ B → u y = v y := by
  refine ⟨fun y => max (-B) (min B (u y)), continuous_const.max (continuous_const.min hu),
    fun y => ?_, fun y hy => ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  · dsimp only
    rw [min_eq_right (abs_le.mp hy).2, max_eq_right (abs_le.mp hy).1]

theorem G_bound_local (hu : Continuous u) (ht : 0 < t) (hB : 0 ≤ B)
    (hb : ∀ y ∈ closedBall x t, |u y| ≤ B) : |G u t x| ≤ B := by
  obtain ⟨v,hv,hn,he⟩ := clip hu hB
  have h : EqOn u v (closedBall x t) := fun y hy => he y (hb y hy)
  rw [G_congr_ball h, ← Real.norm_eq_abs]
  exact G_bound hv hn ht x

private theorem GG_derivatives (hu : Continuous u) (ht : 0 < t) (hB : 0 ≤ B)
    (hb : ∀ y, ‖u y‖ ≤ B) (x : E) :
    ‖fderiv ℝ (GG u t) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)*B ∧
    ‖fderiv ℝ (fderiv ℝ (GG u t)) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)^2*B := by
  refine ⟨G_deriv_bound (continuous_G hu t) hB (G_bound hu hb ht) ht x, ?_⟩
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp (G_one hu ht)
  have he : fderiv ℝ (GG u t) = G (fderiv ℝ (G u t)) t :=
    funext fun y => (G_deriv hd hc t y).fderiv
  rw [he, sq, mul_assoc]
  exact G_deriv_bound hc (by positivity) (G_deriv_bound hu hB hb ht) ht x

theorem GG_bounds (hu : Continuous u) (ht : 0 < t) (hB : 0 ≤ B)
    (hb : ∀ y ∈ closedBall x (2*t), |u y| ≤ B) :
    |GG u t x| ≤ B ∧
    ‖fderiv ℝ (GG u t) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)*B ∧
    ‖fderiv ℝ (fderiv ℝ (GG u t)) x‖ ≤ (4*((Module.finrank ℝ E:ℝ)+1)/t)^2*B := by
  constructor
  · apply G_bound_local (continuous_G hu t) ht hB
    intro y hy
    apply G_bound_local hu ht hB
    intro z hz
    exact hb z (mem_closedBall.mpr ((dist_triangle z y x).trans
      ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans_eq (two_mul t).symm)))
  let A := 4*((Module.finrank ℝ E:ℝ)+1)/t
  have h (C : ℝ) (hC : B < C) :
      ‖fderiv ℝ (GG u t) x‖ ≤ A*C ∧ ‖fderiv ℝ (fderiv ℝ (GG u t)) x‖ ≤ A^2*C := by
    have hi : closedBall x (2*t) ⊆ {y | |u y| < C} := fun y hy => (hb y hy).trans_lt hC
    obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall x (2*t)).exists_cthickening_subset_open
      (isOpen_lt hu.abs continuous_const) hi
    rw [cthickening_closedBall hδ.le (by positivity) x] at hsub
    obtain ⟨v,hv,hn,he⟩ := clip hu (hB.trans hC.le)
    have hg : GG u t =ᶠ[𝓝 x] GG v t := by
      filter_upwards [closedBall_mem_nhds x hδ] with p hp
      apply G_congr_ball
      intro y hy
      apply G_congr_ball
      intro z hz
      have hz' : z ∈ closedBall x (δ+2*t) := by
        rw [mem_closedBall] at hp hy hz ⊢
        linarith [dist_triangle z y p, dist_triangle z p x]
      exact he z (le_of_lt (hsub hz'))
    rw [hg.fderiv_eq, hg.fderiv.fderiv_eq]
    exact GG_derivatives hv ht (hB.trans hC.le) hn x
  have hl : Tendsto (fun C : ℝ => C) (𝓝[>] B) (𝓝 B) := nhdsWithin_le_nhds
  constructor
  · apply ge_of_tendsto (hl.const_mul A)
    filter_upwards [self_mem_nhdsWithin] with C hC
    exact (h C hC).1
  · apply ge_of_tendsto (hl.const_mul (A^2))
    filter_upwards [self_mem_nhdsWithin] with C hC
    exact (h C hC).2

end InteriorCMA.Regularity
