import InteriorCMA.Endpoint

/-!
# A smooth Newton potential at scale s

The slope of the radial profile is zero near the origin and agrees
with the Newton slope for squared radii at least one half.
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

def slope (n : ℕ) (q : ℝ) : ℝ := gate q / q^n

def P (n : ℕ) (q : ℝ) : ℝ :=
  (1 - (n:ℝ))⁻¹ + ∫ r in (1:ℝ)..q, slope n r

def profile (x : X) : ℝ := P n (‖x‖^2)

def regular (s : ℝ) (x : X) : ℝ :=
  (s^2/s^d) * P n (‖s⁻¹ • x‖^2)

theorem dim (n : ℕ) : Module.finrank ℝ (ComplexModel n) = 2*n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  simp [ComplexModel]

theorem slope_smooth (n : ℕ) : ContDiff ℝ ∞ (slope n) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst q
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with z hz
    simp [slope, gate_zero hz.le]
  have hs := gate_smooth
  unfold slope
  fun_prop (disch := positivity)

theorem P_hasDeriv (n : ℕ) (q : ℝ) : HasDerivAt (P n) (slope n q) q := by
  have hs := (slope_smooth n).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 1 q)
    hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt).const_add _

theorem P_smooth (n : ℕ) : ContDiff ℝ ∞ (P n) := by
  rw [contDiff_infty_iff_deriv, show deriv (P n) = slope n from
    funext fun q => (P_hasDeriv n q).deriv]
  exact ⟨fun q => (P_hasDeriv n q).differentiableAt, slope_smooth n⟩

theorem profile_smooth (n : ℕ) : ContDiff ℝ ∞ (profile : ComplexModel n → ℝ) :=
  (P_smooth n).comp (contDiff_id.norm_sq ℝ)

theorem regular_smooth (_hn : 2 ≤ n) (_hs : 0 < s) :
    ContDiff ℝ ∞ (regular s : X → ℝ) :=
  contDiff_const.mul ((profile_smooth n).comp
    (by fun_prop : ContDiff ℝ ∞ (fun x : X => s⁻¹ • x)))

end PDEWeak.RoughNewton
