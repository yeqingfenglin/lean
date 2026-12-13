import CriticalMT.InteriorSpike
import CriticalMT

/-!
# Optimality of the volume–capacity exponent

A logarithmic radial profile sits strictly below all capacity tests on
a small ball. Comparison bounds the relative capacity from above. The
normalized volume of the small ball supplies the opposite inequality.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh smoothDensity)
noncomputable section
namespace CriticalMT

variable {n : ℕ} {r s : ℝ}

/-- An elementary sufficient depth for a capacity upper bound. -/
theorem small_ball_capacity (hn : 0 < n) (hr : 0 < r) (hr' : r < 1) (hs : 0 < s)
    (hdepth : s < -2 * Real.log r - Real.log 2) :
    ballCapacity (closedBall (0 : ComplexModel n) r) ≤ ENNReal.ofReal ((1/s)^n) := by
  let b := (r^2)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let B := complexUnitBall n
  let f := spike (0 : ComplexModel n) 1 b
  have hF (x) : f x = ((n:ℝ)+1) * Real.log ((1+b*‖x‖^2)/(1+b)) := by
    simp [f,spike_apply]
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  have hz : EqOn f 0 (frontier (B : Set (ComplexModel n))) := by
    intro x hx
    change x ∈ frontier (ball (0 : ComplexModel n) 1) at hx
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hx
    simp [hF, hx, div_self (show 1+b ≠ 0 by positivity)]
  have hf : IsE0 B f := smooth_memE0 (R := 1) (W := ⊤) (by exact Subset.rfl)
    (subset_univ _) (spike_smooth hb _ _).contDiffOn
    (isLocallyBoundedPshOn_of_isSmoothPshOn (spike_psh hb 0 1 B)).1 hz
  let c := (1/s) / ((n:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  let u (x) := c * f x
  have hu : IsE0 B u := hf.const_mul hc
  have hlow (x) (hx : x ∈ closedBall (0 : ComplexModel n) r) : u x < -1 := by
    have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
    have h₁ : 1+b*‖x‖^2 ≤ 2 := by
      have he : b*r^2 = 1 := inv_mul_cancel₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx' 2) hb.le]
    have h₂ : -2 * Real.log r ≤ Real.log (1+b) := by
      have h := Real.log_le_log hb (show b ≤ 1+b by linarith)
      rw [show b = (r^2)⁻¹ from rfl, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at h
      linarith
    have h₃ := Real.log_le_log (by positivity) h₁
    unfold u
    rw [hF, ← mul_assoc, show c*((n:ℝ)+1) = 1/s from div_mul_cancel₀ _ (by positivity),
      Real.log_div (by positivity) (by positivity), one_div, inv_mul_lt_iff₀ hs]
    linarith
  have hKB : closedBall (0 : ComplexModel n) r ⊆ B := closedBall_subset_ball hr'
  refine le_trans (b := topMeasure hu.locallyBoundedPsh univ) ?_ ?_
  · unfold ballCapacity
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun h => ?_
    have hsub : closedBall (0 : ComplexModel n) r ⊆ {x ∈ B | u x < v x} :=
      fun x hx => ⟨hKB hx, (hlow x hx).trans_le (h x (hKB hx)).1⟩
    refine (measure_mono hsub).trans ((topMeasure_comparison hu.locallyBoundedPsh hv
      hu.finiteMass ?_).trans (measure_mono (subset_univ _)))
    intro ε hε
    obtain ⟨L, hL, hLB, hnear⟩ := hu.exists_compact_sublevel
      (isCompact_closure_complexUnitBall n) hε
    exact ⟨L, hL, hLB, fun x hx => by linarith only [(h x hx.1).2, hnear x hx]⟩
  · change topMeasure (locallyBoundedPsh_const_mul hf.locallyBoundedPsh hc) univ ≤ _
    rw [topMeasure_const_mul hf.locallyBoundedPsh hc, Measure.smul_apply, smul_eq_mul]
    have hm : topMeasure hf.locallyBoundedPsh univ ≤ ENNReal.ofReal (((n:ℝ)+1)^n) :=
      spike_mass hn zero_lt_one hb 0
    refine (mul_le_mul_right hm _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      show c*((n:ℝ)+1) = 1/s from div_mul_cancel₀ _ (by positivity)]

theorem small_ball_volume (hn : 0 < n) (hr : 0 < r) :
    (ballVolume (closedBall (0 : ComplexModel n) r)).toReal = r^(2*n) := by
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  rw [ballVolume_eq measurableSet_closedBall, InnerProductSpace.volume_closedBall_of_dim_even hd, hd, ← ENNReal.ofReal_pow hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- Any larger coefficient fails for a concentric compact ball, even
if the logarithmic prefactor is allowed to be arbitrarily large. -/
theorem volume_capacity_sharp (hn : 0 < n) {c : ℝ} (hc : 2 * Real.pi * n < c) (M : ℝ) :
    ∃ K : Set (ComplexModel n), IsCompact K ∧ K ⊆ complexUnitBall n ∧
      0 < paperCapacity K ∧
      Real.exp (M - c / paperCapacity K ^ (1/(n:ℝ))) < (ballVolume K).toReal := by
  let d := c / (2 * Real.pi)
  have hd : (n:ℝ) < d := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hd0 : 0 < d := lt_trans (by positivity) hd
  obtain ⟨L,hL⟩ := exists_gt (max (Real.log 2 + 1)
    ((M + d*(Real.log 2 + 1))/(2*(d-(n:ℝ)))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀ (by linarith)] at h₂
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₀ : 0 < L := by linarith
  let s := 2*L - Real.log 2 - 1
  let r := Real.exp (-L)
  let K := closedBall (0 : ComplexModel n) r
  have hs : 0 < s := by unfold s; linarith
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h₀)
  have hKB : K ⊆ complexUnitBall n := closedBall_subset_ball hr'
  have hK : IsCompact K := isCompact_closedBall _ _
  have he : Real.log r = -L := Real.log_exp _
  have hm := small_ball_capacity hn hr hr' hs (by rw [he]; unfold s; linarith)
  have hv : (ballVolume K).toReal = r^(2*n) := small_ball_volume hn hr
  have hpos : 0 < (ballCapacity K).toReal := by
    refine lt_of_lt_of_le ?_ (ENNReal.toReal_mono (ballCapacity_lt_top hn hK hKB).ne
      (ballVolume_le_capacity hK.measurableSet hKB))
    rw [hv]
    positivity
  have hp : 0 < paperCapacity K := by unfold paperCapacity; positivity
  have hb : paperCapacity K ≤ (2 * Real.pi * (1/s))^n := by
    rw [paperCapacity, mul_pow (2 * Real.pi) (1/s)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (1/s)^n by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have ht := Real.rpow_le_rpow hp.le hb (by positivity : (0:ℝ) ≤ 1/(n:ℝ))
  rw [one_div (n:ℝ), Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at ht
  have hb' : d * s ≤ c / paperCapacity K ^ (1/(n:ℝ)) := by
    rw [one_div (n:ℝ)]
    exact le_trans (le_of_eq (by unfold d; field_simp : d*s = c / (2 * Real.pi * (1/s))))
      (div_le_div_of_nonneg_left (by linarith [show 0 < 2 * Real.pi * (n:ℝ) by positivity])
        (by positivity) ht)
  refine ⟨K,hK,hKB,hp,?_⟩
  rw [hv, ← Real.log_lt_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow, he]
  push_cast
  unfold s at hb'
  linarith

end CriticalMT
