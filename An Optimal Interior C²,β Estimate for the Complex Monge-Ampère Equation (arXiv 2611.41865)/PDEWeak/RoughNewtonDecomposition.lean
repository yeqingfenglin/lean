import PDEWeak.RoughNewtonNormalized
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Harmonic part of the normalized fundamental solution

On B(5/4) the difference between u and the normalized potential
agrees with a globally smooth function. This gives the classical
harmonicity of the difference and an interior Hessian bound.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w F p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

open InnerProductSpace

theorem Represents.harmonic_on (h : Represents o u w)
    (hn : 2 ≤ n) (hu : Continuous u) (hB : 0 ≤ B)
    (hw : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B) :
    HarmonicOnNhd (u - conv fundamental (mask o w)) (ball o (5/4)) := by
  intro x hx
  have he := (h.fundamental_remainder hn hu hB hw hb).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds hx)
  have hd : ContDiff ℝ ∞ ((∫ y : X, rho n y)⁻¹ • remainder o u w) :=
    (remainder_smooth hn hu hw).const_smul (∫ y : X, rho n y)⁻¹
  refine ⟨(contDiff_infty.mp hd 2).contDiffAt.congr_of_eventuallyEq he,?_⟩
  filter_upwards [isOpen_ball.eventually_mem hx] with y hy
  exact h.fundamental_harmonic hn hu hB hw hb hy

/-- The normalized potential and a smooth harmonic function sum to u.
The Hessian bound uses only the dimension and two local bounds. -/
theorem harmonic_part (hn : 2 ≤ n) (hB : 0 ≤ B) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (u w : X → ℝ), Continuous u →
      (∀ y ∈ ball o 2, |u y| ≤ U) → Represents o u w →
      Integrable (mask o w) volume → (∀ᵐ y, |mask o w y| ≤ B) →
      let V := conv fundamental (mask o w)
      ContinuousOn V (ball o (5/4)) ∧
        ∃ F : X → ℝ, ContDiff ℝ ∞ F ∧ HarmonicOnNhd F (ball o (5/4)) ∧
          EqOn u (V + F) (ball o (5/4)) ∧
          (∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) := by
  let _ : NeZero n := ⟨by omega⟩
  let m := ∫ y : X, rho n y
  have hm : 0 < m := mass_pos n
  obtain ⟨D,hD,hd⟩ := conv_bound hn hB
  obtain ⟨C,hC,h⟩ := harmonic_hessian hn (show 0 ≤ U + m⁻¹*D by positivity)
  refine ⟨C,hC,?_⟩
  intro o u w hu hb hΔ hw hw'
  let F := m⁻¹ • remainder o u w
  let V := conv fundamental (mask o w)
  have hF : ContDiff ℝ ∞ F := (remainder_smooth hn hu hw).const_smul m⁻¹
  have he : EqOn (u - V) F (ball o (5/4)) := hΔ.fundamental_remainder hn hu hB hw hw'
  have hs : EqOn u (V + F) (ball o (5/4)) := by
    intro x hx
    exact sub_eq_iff_eq_add'.mp (he hx)
  have hV : ContinuousOn V (ball o (5/4)) := by
    apply (hu.sub hF.continuous).continuousOn.congr
    intro x hx
    exact (sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp (he hx))).symm
  have hh : HarmonicOnNhd F (ball o (5/4)) := by
    intro x hx
    apply (harmonicAt_congr_nhds (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).mp
    exact hΔ.harmonic_on hn hu hB hw hw' x hx
  refine ⟨hV,F,hF,hh,hs,h o F hF (fun x hx => (hh x hx).2.eq_of_nhds) ?_⟩
  intro x hx
  rw [← he hx, Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add (hb x (ball_subset_ball (by norm_num) hx)) ?_)
  unfold V
  rw [fundamental_conv,abs_mul,abs_of_pos (inv_pos.mpr hm)]
  exact mul_le_mul_of_nonneg_left (hd o _ hw' (mask_support o w) x hx) (by positivity)

end PDEWeak.RoughNewton
