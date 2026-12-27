import PDEWeak.LLZNorm
import PDEWeak.BedfordTaylor
import InteriorCMA.RadialFlux

/-!
# A logarithmic density in complex dimension two

In the first complex coordinate put r = |z₀|² and q(r) = 1/(8-log r),
extended by zero at r = 0. The potential ‖z‖² + r q(r) gives the
density 1 + q + 2 q² + 2 q³. The positive regularizations below are
used independently in the Bedford–Taylor and distributional arguments.
-/
set_option autoImplicit false
open Metric Set
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughModel

abbrev Space := ComplexModel 2

def radial (z : Space) : ℝ := ‖z 0‖^2

def q (r : ℝ) : ℝ := if r = 0 then 0 else (8 - Real.log r)⁻¹

def profile (r : ℝ) : ℝ := r * q r

def value (t : ℝ) : ℝ := 1 + t + 2*t^2 + 2*t^3

def rootProfile (r : ℝ) : ℝ := Real.sqrt (value (q r))

def solution (z : Space) : ℝ := ‖z‖^2 + profile (radial z)

def density (z : Space) : ℝ := value (q (radial z))

def smoothPotential (ε : ℝ) (z : Space) : ℝ := ‖z‖^2 + profile (radial z + ε)

def smoothRoot (ε : ℝ) (z : Space) : ℝ := rootProfile (radial z + ε)

theorem radial_nonneg (z : Space) : 0 ≤ radial z := sq_nonneg _

theorem radial_le (z : Space) : radial z ≤ ‖z‖^2 := by
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z 0) 2

theorem radial_lt {z : Space} (hz : z ∈ ball (0:Space) 2) : radial z < 4 :=
  (radial_le z).trans_lt (by nlinarith [norm_nonneg z,mem_ball_zero_iff.mp hz])

@[simp] theorem q_zero : q 0 = 0 := if_pos rfl

theorem q_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 5) : 0 < q r := by
  rw [q,if_neg hr.ne']
  exact inv_pos.mpr (by linarith [Real.log_le_sub_one_of_pos hr])

theorem q_range {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 5) : q r ∈ Icc (0:ℝ) 1 := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  refine ⟨(q_pos h hr').le,?_⟩
  rw [q,if_neg h.ne']
  exact inv_le_one_of_one_le₀ (by linarith [Real.log_le_sub_one_of_pos h])

theorem value_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ value t := by
  unfold value
  linarith [sq_nonneg t,pow_nonneg ht 3]

end PDEWeak.RoughModel
