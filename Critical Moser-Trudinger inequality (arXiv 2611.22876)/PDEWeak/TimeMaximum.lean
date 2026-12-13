import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.LocalExtr
import PshLines.FirstPass.ComplexManifold

/-!
# Time comparison at spatial maxima

The maximum of the tilted function may occur at the final time. Only
earlier times are used in the slope estimate.
-/

set_option autoImplicit false

open Filter Metric Set
open scoped Topology
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak

/-- At a positive time of maximal tilted value, the derivative of the
original function is at least the slope of the tilt. -/
theorem tilt_le_deriv {g : ℝ → ℝ} {t d ε : ℝ} (ht : 0 < t)
    (hg : HasDerivAt g d t)
    (hmax : ∀ s ∈ Icc 0 t, g s - ε * s ≤ g t - ε * t) : ε ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hg).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioi.mem_nhds ht)] with s hs hs₀
  have hst : s < t := hs
  have hs' : 0 < s := hs₀
  rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hst)]
  linarith [hmax s ⟨hs'.le, hst.le⟩]

/-- Nonpositive initial and boundary data propagate whenever the time
derivative is nonpositive at each interior spatial local maximum. -/
theorem parabolic_nonpos {n : ℕ} {T : ℝ} (hT : 0 < T) {F : ℝ → ComplexModel n → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1))
    (hi : ∀ x ∈ closedBall (0 : ComplexModel n) 1, F 0 x ≤ 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x ∈ sphere (0 : ComplexModel n) 1, F t x ≤ 0)
    (hd : ∀ t ∈ Ioc 0 T, ∀ x ∈ ball (0 : ComplexModel n) 1, IsLocalMax (F t) x →
      ∃ d : ℝ, HasDerivAt (fun s => F s x) d t ∧ d ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : ComplexModel n) 1, F t x ≤ 0 := by
  intro t ht x hx
  by_contra! hpos
  let ε := F t x / (2 * T)
  have hε : 0 < ε := div_pos hpos (by positivity)
  have htilt : 0 < F t x - ε * t := by
    have he : ε * (2 * T) = F t x := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hε.le]
  let K := Icc 0 T ×ˢ closedBall (0 : ComplexModel n) 1
  let G (p : ℝ × ComplexModel n) := F p.1 p.2 - ε * p.1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hG : ContinuousOn G K := hc.sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, hmax⟩ := hK.exists_isMaxOn ⟨(t, x), ht, hx⟩ hG
  have hcmp (r : ℝ) (hr : r ∈ Icc 0 T) (z : ComplexModel n) (hz : z ∈ closedBall 0 1) :
      F r z - ε * r ≤ F s y - ε * s := hmax (show (r, z) ∈ K from ⟨hr, hz⟩)
  have hsy : 0 < F s y :=
    (htilt.trans_le (hcmp t ht x hx)).trans_le (sub_le_self _ (mul_nonneg hε.le hs.1))
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (fun he => hsy.not_ge (he ▸ hi y hy))
  have hy' : y ∈ ball (0 : ComplexModel n) 1 := by
    apply mem_ball.mpr
    exact lt_of_le_of_ne (mem_closedBall.mp hy) (fun he => hsy.not_ge (hb s hs y (mem_sphere.mpr he)))
  have hlocal : IsLocalMax (F s) y := by
    apply IsMaxOn.isLocalMax (s := closedBall (0 : ComplexModel n) 1) _ (closedBall_mem_nhds_of_mem hy')
    intro z hz
    exact (sub_le_sub_iff_right _).mp (hcmp s hs z hz)
  obtain ⟨d, hd', hd₀⟩ := hd s ⟨hs₀, hs.2⟩ y hy' hlocal
  exact hε.not_ge ((tilt_le_deriv hs₀ hd' (ε := ε)
    (fun r hr => hcmp r ⟨hr.1, hr.2.trans hs.2⟩ y hy)).trans hd₀)

end PDEWeak
