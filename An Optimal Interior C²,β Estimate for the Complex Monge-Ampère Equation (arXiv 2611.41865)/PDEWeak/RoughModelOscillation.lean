import PDEWeak.RoughModelDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Failure of all positive Hölder exponents

Along a real ray in the first coordinate the oscillation is at least
the reciprocal of 8 minus twice the logarithm of the radius. This is an
obstruction on every neighbourhood of the origin.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian
open scoped Topology ContDiff ENNReal ComplexOrder
open PshLines PshLines.FirstPass.MongeAmpere InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel
variable {r t ε : ℝ} {z : Space}

theorem slow_decay {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ β < q (t^2) := by
  have h₁ : Tendsto (fun t : ℝ => t ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have h₂ := tendsto_log_mul_rpow_nhdsGT_zero hβ
  have hlim : Tendsto (fun t : ℝ => C * (8 * t ^ β - 2 * (Real.log t * t ^ β)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using ((h₁.const_mul 8).sub (h₂.const_mul 2)).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht ht'
  have hp : 0 < t^2 := sq_pos_of_pos ht'.1
  rw [q,if_neg hp.ne',Real.log_pow,Nat.cast_ofNat]
  have hh : 0 < 8 - 2 * Real.log t := by
    linarith [Real.log_nonpos ht'.1.le ht'.2.le]
  rw [← one_div,lt_div_iff₀ hh]
  linarith only [ht]

theorem density_oscillation {β : ℝ} (hβ : 0 < β) (hr : 0 < r) (C : ℝ) :
    ∃ z ∈ ball (0:Space) r, C * dist z 0 ^ β < |density z - density 0| := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ β < q (t^2) ∧ t ∈ Ioo 0 r ∧ t ∈ Ioo 0 1 := by
    filter_upwards [slow_decay hβ C,Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT zero_lt_one]
      with t ht ht' ht1 using ⟨ht,ht',ht1⟩
  obtain ⟨t,ht,ht',ht1⟩ := h.exists
  let z : Space := t • coordinateVector 0
  have hn : dist z 0 = t := by
    simp [z,coordinateVector,norm_smul,Real.norm_of_nonneg ht'.1.le]
  have hrad : radial z = t^2 := by
    simp [z,radial,coordinateVector,Real.norm_of_nonneg ht'.1.le]
  have h0 : density 0 = 1 := by simp [density,value,radial]
  have hq := q_pos (sq_pos_of_pos ht'.1) (by nlinarith [ht1.1,ht1.2])
  refine ⟨z, mem_ball.mpr (hn.trans_lt ht'.2), ?_⟩
  rw [hn,h0,density,hrad]
  apply lt_of_lt_of_le ht
  apply le_trans _ (le_abs_self _)
  unfold value
  linarith [sq_nonneg (q (t^2)),pow_nonneg hq.le 3]

theorem density_not_holder {β : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ¬ ∃ C : ℝ, ∀ x ∈ ball (0:Space) r, ∀ y ∈ ball (0:Space) r,
        |density y - density x| ≤ C * dist y x ^ β := by
  rintro ⟨C,hC⟩
  obtain ⟨z,hz,h⟩ := density_oscillation hβ hr C
  exact h.not_ge (hC _ (mem_ball_self hr) z hz)

end PDEWeak.RoughModel
