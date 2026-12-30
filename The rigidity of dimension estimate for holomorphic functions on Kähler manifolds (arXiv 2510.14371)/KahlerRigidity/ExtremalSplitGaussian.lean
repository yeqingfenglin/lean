/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Heat/Kernel/Gaussian/{Decay,Normalization}.lean
and PoincareLib/MeasureTheory/Integral/GaussianMoment/Bounds.lean.
-/
import PoincareLib.Geometry.Riemannian.Heat.Kernel.Gaussian.Decay
import PoincareLib.MeasureTheory.Integral.GaussianMoment.Basic
import Mathlib.Tactic

/-!
# Scale-invariant Gaussian bounds and moments at all positive times

The exponential volume factor disappears under nonnegative Ricci
curvature, allowing the same estimates at small and large scales.
The moment order is arbitrary.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open MeasureTheory Poincare.MeasureTheory.GaussianMoment PoincareMT.LeviCivitaData
open scoped ENNReal

/-- Two-ball Harnack and integrated Gaussian estimates give a one-sided
bound, with the volume measured at the first endpoint. -/
theorem gaussian_estimate (n : ℕ) {t d V W h I : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (hV : 0 < V) (hW : 0 < W)
    (hvol : V ≤ ((d + Real.sqrt t) / Real.sqrt t)^n * W)
    (havg : h ≤ Real.exp (2 * (n:ℝ) * Real.log 3 + 1) / (V*W) * I)
    (hi : I ≤ Real.sqrt V * Real.sqrt W *
      Real.exp (-(max (d - 2 * Real.sqrt t) 0)^2 / (48*t))) :
    h ≤ Real.exp (2*(n:ℝ)*Real.log 3 + 13/12 + 48*(n:ℝ)^2) / V *
      Real.exp (-d^2 / (192*t)) := by
  let r := Real.sqrt t
  let s := d / r
  let A := 2*(n:ℝ)*Real.log 3 + 13/12
  let Q := Real.exp ((n:ℝ)*s)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hs : 0 ≤ s := div_nonneg hd hr.le
  have hQ : 1 ≤ Q := Real.one_le_exp_iff.mpr (by positivity)
  have hratio : (d+r) / r = 1+s := by
    unfold s
    rw [add_div,div_self hr.ne',add_comm]
  have hV' : V ≤ Q * W := by
    change V ≤ ((d+r) / r)^n * W at hvol
    rw [hratio] at hvol
    apply le_trans hvol
    unfold Q
    rw [Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp s) _) hW.le
  have hsqrt : Real.sqrt V ≤ Q * Real.sqrt W := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ Q * Real.sqrt W)).mpr
    rw [mul_pow,Real.sq_sqrt hW.le]
    exact hV'.trans (mul_le_mul_of_nonneg_right (by nlinarith : Q ≤ Q^2) hW.le)
  have hW' : V ≤ (Real.sqrt V * Real.sqrt W) * Q := by
    have h := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg V)
    rw [← sq,Real.sq_sqrt hV.le] at h
    linarith
  have hroot : V*W = (Real.sqrt V * Real.sqrt W)^2 := by
    rw [mul_pow,Real.sq_sqrt hV.le,Real.sq_sqrt hW.le]
  have hbound : h ≤ Real.exp A / (Real.sqrt V * Real.sqrt W) *
      Real.exp (-d^2/(96*t)) := by
    have h₁ := hi.trans (mul_le_mul_of_nonneg_left
      (exp_neg_sq_max_sub_two_sqrt_le hd ht) (by positivity))
    apply (havg.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq
    rw [hroot,show Real.exp A = Real.exp (2*(n:ℝ)*Real.log 3+1)*Real.exp (1/12) by
      unfold A; rw [← Real.exp_add]; congr 1; ring]
    field_simp
  have he : (n:ℝ)*s - d^2/(96*t) ≤ 48*(n:ℝ)^2 - d^2/(192*t) := by
    have hs' : s^2 = d^2/t := by unfold s r; rw [div_pow,Real.sq_sqrt ht.le]
    rw [show d^2/(96*t)=s^2/96 by rw [hs']; ring,
      show d^2/(192*t)=s^2/192 by rw [hs']; ring]
    nlinarith [sq_nonneg (s-96*(n:ℝ))]
  have hden : Real.exp A / (Real.sqrt V * Real.sqrt W) ≤ Real.exp A * Q / V := by
    rw [div_le_div_iff₀ (by positivity) hV]
    exact (mul_le_mul_of_nonneg_left hW' (Real.exp_pos A).le).trans_eq (by ring)
  refine hbound.trans ((mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le).trans ?_)
  unfold Q
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add]
  apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hV.le
  unfold A
  rw [neg_div,neg_div]
  linarith

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Dyadic powers are not needed. Shells of width √t give an integrable
majorant uniform in the choice of positive time. -/
theorem gaussian_moment (μ : Measure X) (x : X) (n k : ℕ)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hpos : 0 < μ.real (Metric.ball x r))
    (hfinite : ∀ R > 0, μ (Metric.ball x R) < ⊤)
    (hgrowth : ∀ R, r ≤ R → μ.real (Metric.ball x R) ≤
      (R/r)^n * μ.real (Metric.ball x r))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hgauss : ∀ y, ‖f y‖ ≤ dist x y ^ k * (A / μ.real (Metric.ball x r)) *
      Real.exp (-dist x y^2 / (192*r^2))) :
    Integrable f μ ∧ (∫ y, ‖f y‖ ∂μ) ≤
      (A * ∑' j : ℕ, ((j:ℝ)+1)^(n+k) * Real.exp (-(j:ℝ)^2 / 192)) * r^k := by
  let V := μ.real (Metric.ball x r)
  let K := fun j : ℕ => (((j:ℝ)+1)*r)^k * (A/V) * Real.exp (-(j:ℝ)^2/192)
  let D := fun j : ℕ => A * (((j:ℝ)+1)^(n+k) * Real.exp (-(j:ℝ)^2/192)) * r^k
  have hR (j : ℕ) : 0 < ((j:ℝ)+1)*r := by positivity
  have hV (j : ℕ) : μ.real (shell x r j) ≤ ((j:ℝ)+1)^n * V := by
    apply (measureReal_mono (shell_subset_ball x r j) (hfinite _ (hR j)).ne).trans
    have hj : r ≤ ((j:ℝ)+1)*r := le_mul_of_one_le_left hr.le (by simp)
    simpa only [mul_div_cancel_right₀ _ hr.ne'] using hgrowth _ hj
  have hD : Summable D := by
    have hsum : Summable (fun j : ℕ => ((j:ℝ)+1)^(n+k)*Real.exp (-(j:ℝ)^2/192)) := by
      simpa only [zero_mul,zero_sub,neg_div] using
        (summable_weight (n+k) 0 (show (0:ℝ)<192 by norm_num))
    exact (hsum.mul_left A).mul_right (r^k)
  have hK (j : ℕ) (y : X) (hy : y ∈ shell x r j) : ‖f y‖ ≤ K j := by
    have he : Real.exp (-dist x y^2/(192*r^2)) ≤ Real.exp (-(j:ℝ)^2/192) := by
      apply Real.exp_le_exp.mpr
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)*r) hy.1 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    apply (hgauss y).trans
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hy.2.le k)
        (div_nonneg hA hpos.le)) he (Real.exp_pos _).le (by unfold V; positivity)
  have hkd (j : ℕ) : K j * μ.real (shell x r j) ≤ D j := by
    have hk : 0 ≤ K j := by unfold K V; positivity
    apply (mul_le_mul_of_nonneg_left (hV j) hk).trans_eq
    have hVne : V ≠ 0 := hpos.ne'
    unfold K D
    rw [mul_pow,pow_add]
    field_simp
  have hh := integrable_of_shell_bounds μ x hr hf K D
    (fun j => (measure_mono (shell_subset_ball x r j)).trans_lt (hfinite _ (hR j))) hK hkd hD
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  unfold D
  rw [tsum_mul_right,tsum_mul_left]

end KahlerRigidity.ExtremalSplit
