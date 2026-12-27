import PDEWeak.RoughNewtonKernelLap

/-!
# Agreement of the smoothed Newton potential with the power potential

The transition has already ended at squared radius one half. Agreement
therefore holds on a neighborhood of the entire exterior, including
the sphere of radius s, so it also holds for the Hessians.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
open Metric Set MeasureTheory Filter Laplacian InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {s : ℝ} {y : ComplexModel n}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

theorem P_eq (hn : 2 ≤ n) {q : ℝ} (hq : 1/2 ≤ q) :
    P n q = (1-(n:ℝ))⁻¹ * q ^ (1-(n:ℝ)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hne : 1-(n:ℝ) ≠ 0 := by linarith
  have hd (x : ℝ) (hx : x ∈ uIcc 1 q) :
      HasDerivAt (fun x : ℝ => (1-(n:ℝ))⁻¹ * x ^ (1-(n:ℝ))) (slope n x) x := by
    have h1 : 1/2 ≤ x := by
      rcases mem_uIcc.mp hx with h|h <;> linarith [h.1]
    have h2 : 0 < x := by linarith
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := 1-(n:ℝ))
      (Or.inl h2.ne')).const_mul (1-(n:ℝ))⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, show 1-(n:ℝ)-1 = -(n:ℝ) by ring,
      Real.rpow_neg h2.le, Real.rpow_natCast] at h
    simpa only [slope, gate_one h1, one_div] using h
  rw [P, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slope_smooth n).continuous.intervalIntegrable _ _), Real.one_rpow, mul_one]
  ring

theorem regular_exterior (hn : 2 ≤ n) (hs : 0 < s) (hy : 1/2 ≤ ‖s⁻¹ • y‖^2) :
    regular s y = 2*potential y := by
  have h0 : y ≠ 0 := by
    intro h
    subst y
    norm_num at hy
  have hy' := norm_pos_iff.mpr h0
  have ht : 0 < ‖s⁻¹ • y‖^2 := by linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hne : 1-(n:ℝ) ≠ 0 := by linarith
  have he : ‖y‖ ^ (2 - ((2*n : ℕ) : ℝ)) = ‖y‖^2 / (‖y‖^2)^n := by
    rw [Real.rpow_sub hy', Real.rpow_two, Real.rpow_natCast, pow_mul]
  rw [regular, P_eq hn hy, Real.rpow_sub ht, Real.rpow_one, Real.rpow_natCast,
    potential, dim, he, Nat.cast_mul, Nat.cast_ofNat,
    show 2-2*(n:ℝ) = 2*(1-(n:ℝ)) by ring,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
    pow_mul]
  field_simp
  rw [← mul_pow, mul_one_div, div_self (by positivity), one_pow]

theorem regular_germ (hn : 2 ≤ n) (hs : 0 < s) (hy : s ≤ ‖y‖) :
    regular s =ᶠ[𝓝 y] (2:ℝ) • potential := by
  have h : 1 ≤ ‖s⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hs, mul_one]
    exact hy
  have hc : Continuous (fun z : X => ‖s⁻¹ • z‖^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
    (show 1/2 < ‖s⁻¹ • y‖^2 by nlinarith))] with z hz
  exact regular_exterior hn hs hz.le

theorem regular_eq (hn : 2 ≤ n) (hs : 0 < s) (hy : s ≤ ‖y‖) :
    regular s y = 2 * potential y :=
  (regular_germ hn hs hy).eq_of_nhds

theorem regular_hessian (hn : 2 ≤ n) (hs : 0 < s) (hy : s ≤ ‖y‖) (a b : X) :
    fderiv ℝ (fderiv ℝ (regular s)) y a b =
      2 * fderiv ℝ (fderiv ℝ potential) y a b := by
  rw [(regular_germ hn hs hy).fderiv.fderiv_eq, second_const]
  rfl

end PDEWeak.RoughNewton
