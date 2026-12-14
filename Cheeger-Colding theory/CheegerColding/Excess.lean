import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Triangle excess on a metric space -/

noncomputable section
set_option autoImplicit false
namespace CheegerColding

open Metric
variable {X : Type*} [MetricSpace X]

/-- The defect in the triangle inequality at x, with poles p and q. -/
def excess (p q x : X) : ℝ := dist p x + dist q x - dist p q

theorem excess_nonneg (p q x : X) : 0 ≤ excess p q x := by
  unfold excess
  rw [dist_comm q x]
  exact sub_nonneg.mpr (dist_triangle p x q)

theorem excess_swap (p q x : X) : excess p q x = excess q p x := by
  unfold excess
  rw [dist_comm p q,add_comm]

theorem excess_le (p q x y : X) : excess p q x ≤ excess p q y + 2 * dist x y := by
  unfold excess
  rw [dist_comm x y]
  linarith only [dist_triangle p y x,dist_triangle q y x]

theorem excess_lipschitz (p q : X) : LipschitzWith 2 (excess p q) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,abs_le]
  norm_num
  constructor <;> linarith only [excess_le p q x y,excess_le p q y x,dist_comm x y]

@[fun_prop]
theorem continuous_excess (p q : X) : Continuous (excess p q) :=
  (excess_lipschitz p q).continuous

/-- A point of a minimizing segment has zero excess. -/
theorem excess_eq_zero_iff {p q x : X} :
    excess p q x = 0 ↔ dist p x + dist x q = dist p q := by
  rw [excess,sub_eq_zero,dist_comm q x]

theorem excess_le_of_between {p q x y : X} (hy : dist p y + dist y q = dist p q) :
    excess p q x ≤ 2 * dist x y := by
  simpa only [excess_eq_zero_iff.mpr hy,zero_add] using excess_le p q x y

end CheegerColding
