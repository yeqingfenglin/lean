import PDEWeak.RoughNewtonTest

/-!
# Splitting off the harmonic remainder

The difference of any two regularizations agrees with the difference
of the corresponding compact kernels. Its Laplacian is the difference
of the two rescaled densities. Testing gives an exact identity at every
positive regularization scale.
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
variable {n : ℕ} {o x y : ComplexModel n} {u v w p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

theorem regular_support (hn : 2 ≤ n) (hs : 0 < s) (hs' : s ≤ 1/8) :
    Function.support (regular s - regular (1/8) : X → ℝ) ⊆ ball (0:X) (1/8) := by
  intro y hy
  by_contra hh
  have hn' : 1/8 ≤ ‖y‖ := by simpa [mem_ball,dist_zero_right] using hh
  exact hy (by rw [Pi.sub_apply,regular_eq hn hs (hs'.trans hn'),
    regular_eq hn (by norm_num) hn',sub_self])

theorem regular_sub (hn : 2 ≤ n) (hs : 0 < s) (hs' : s ≤ 1/8) :
    (regular s - regular (1/8) : X → ℝ) =
      cap (regular s) - cap (regular (1/8)) := by
  funext y
  by_cases hy : ‖y‖ < 3
  · rw [Pi.sub_apply,Pi.sub_apply,(cap_near _ hy).eq_of_nhds,(cap_near _ hy).eq_of_nhds]
  have hh : 1/8 ≤ ‖y‖ := by linarith
  rw [Pi.sub_apply,Pi.sub_apply,cap,cap,regular_eq hn hs (hs'.trans hh),
    regular_eq hn (by norm_num) hh,sub_self,sub_self]

theorem regular_lap_difference (hn : 2 ≤ n) (hs : 0 < s) :
    Δ (regular s - regular (1/8) : X → ℝ) = averageKernel s - averageKernel (1/8) := by
  have h (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (regular t : X → ℝ) :=
    contDiff_infty.mp (regular_smooth hn ht) 2
  funext y
  rw [(h _ hs).contDiffAt.laplacian_sub (h (1/8) (by norm_num)).contDiffAt,
    regular_lap hn hs,regular_lap hn (by norm_num)]
  rfl

/-- A globally smooth function that represents the local harmonic part. -/
def remainder (o : X) (u w : X → ℝ) :=
  conv (averageKernel (1/8)) u - conv (cap (regular (1/8))) (mask o w)

theorem Represents.regular_split (h : Represents o u w)
    (hn : 2 ≤ n) (hu : Continuous u) (hw : Integrable (mask o w) volume)
    (hx : x ∈ ball o (5/4)) (hs : 0 < s) (hs' : s ≤ 1/8) :
    conv (regular s) (mask o w) x + remainder o u w x = approx n s u x := by
  have hc : (0:ℝ) < 1/8 := by norm_num
  have hp : ContDiff ℝ ∞ (regular s - regular (1/8) : X → ℝ) :=
    (regular_smooth hn hs).sub (regular_smooth hn hc)
  have he := h.test_kernel hx hp (regular_support hn hs hs')
  rw [regular_lap_difference hn hs, regular_sub hn hs hs',
    conv_sub (cap_smooth (regular_smooth hn hs)) (cap_compact _)
      (cap_smooth (regular_smooth hn hc)) (cap_compact _) hw.locallyIntegrable,
    conv_sub (average_smooth _) (average_compact hs)
      (average_smooth _) (average_compact hc) hu.locallyIntegrable,
    cap_conv hx,average_conv s] at he
  rw [remainder,Pi.sub_apply]
  linarith only [he]

/-- The Newton potential here is twice the unnormalized power potential.
Its mass is exactly the factor that multiplies u. -/
theorem Represents.split (h : Represents o u w)
    (hn : 2 ≤ n) (hu : Continuous u) (hB : 0 ≤ B)
    (hw : Integrable (mask o w) volume) (hb : ∀ᵐ y, |mask o w y| ≤ B)
    (hx : x ∈ ball o (5/4)) :
    newtonPotential o w x + remainder o u w x = u x * ∫ y : X, rho n y := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn hu.continuousOn
  have hpos := (norm_nonneg _).trans (hM x (mem_closedBall_self (by norm_num)))
  have hlim := tendsto_approx n hu hpos (fun y hy =>
    (Real.norm_eq_abs _).symm.trans_le (hM y (ball_subset_closedBall hy))) (mem_ball_self one_pos)
  have hd := (regular_limit hn hB hw hb x).add_const (remainder o u w x)
  exact tendsto_nhds_unique (hd.congr (fun j =>
    h.regular_split hn hu hw hx (scale_bounds j).1 (scale_bounds j).2)) hlim

end PDEWeak.RoughNewton
