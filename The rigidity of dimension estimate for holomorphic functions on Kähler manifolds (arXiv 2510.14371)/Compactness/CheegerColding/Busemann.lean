import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Busemann functions of oriented lines

We use the sign for which the height of the point at time `s` is `s`.
The supremum over real times agrees with the forward limit.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Set
open scoped Topology

/-- Every pair of points is joined by a constant-speed minimizing segment.
Only the values on the unit interval matter. -/
def HasSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = dist s t * dist x y

variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- Reverse the orientation of a parametrized line. -/
def reverseLine (γ : ℝ → X) (t : ℝ) : X := γ (-t)

theorem reverseLine_isometry (hγ : Isometry γ) : Isometry (reverseLine γ) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [reverseLine, reverseLine, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
    neg_sub_neg, abs_sub_comm]

/-- Forward Busemann height, with the origin at time zero. -/
def busemann (γ : ℝ → X) (x : X) : ℝ := ⨆ t : ℝ, t - dist x (γ t)

theorem busemann_monotone (hγ : Isometry γ) (x : X) :
    Monotone (fun t : ℝ => t - dist x (γ t)) := by
  intro s t hst
  have h := dist_triangle x (γ s) (γ t)
  rw [hγ.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  dsimp only
  linarith only [h]

theorem busemann_bddAbove (hγ : Isometry γ) (x : X) :
    BddAbove (range (fun t : ℝ => t - dist x (γ t))) := by
  refine ⟨dist x (γ 0), ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := dist_triangle (γ t) x (γ 0)
  rw [hγ.dist_eq, Real.dist_eq, sub_zero, dist_comm (γ t)] at h
  dsimp only
  linarith only [h, le_abs_self t]

theorem le_busemann (hγ : Isometry γ) (x : X) (t : ℝ) :
    t - dist x (γ t) ≤ busemann γ x :=
  le_ciSup (busemann_bddAbove hγ x) t

theorem tendsto_busemann (hγ : Isometry γ) (x : X) :
    Tendsto (fun t : ℝ => t - dist x (γ t)) atTop (𝓝 (busemann γ x)) :=
  tendsto_atTop_ciSup (busemann_monotone hγ x) (busemann_bddAbove hγ x)

theorem busemann_lipschitz (hγ : Isometry γ) : LipschitzWith 1 (busemann γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  apply le_of_tendsto ((tendsto_busemann hγ x).dist (tendsto_busemann hγ y))
  refine Eventually.of_forall fun t => ?_
  rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one, one_mul]
  exact abs_dist_sub_le x y (γ t)

theorem busemann_line (hγ : Isometry γ) (s : ℝ) : busemann γ (γ s) = s := by
  refine tendsto_nhds_unique (tendsto_busemann hγ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hγ.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith

/-- The limiting excess between the two distant poles measures the gap
between the forward and backward Busemann heights. -/
theorem tendsto_busemann_excess (hγ : Isometry γ) (x : X) :
    Tendsto (fun t : ℝ => dist x (γ t) + dist x (γ (-t)) - 2*t) atTop
      (𝓝 (-(busemann γ x + busemann (reverseLine γ) x))) := by
  refine ((tendsto_busemann hγ x).add
    (tendsto_busemann (reverseLine_isometry hγ) x)).neg.congr' ?_
  refine Eventually.of_forall fun t => ?_
  dsimp only [reverseLine]
  linarith

theorem busemann_sum_nonpos (hγ : Isometry γ) (x : X) :
    busemann γ x + busemann (reverseLine γ) x ≤ 0 := by
  apply neg_nonneg.mp
  apply ge_of_tendsto (tendsto_busemann_excess hγ x)
  refine Eventually.of_forall fun t => ?_
  have h := dist_triangle (γ t) x (γ (-t))
  rw [hγ.dist_eq, dist_comm (γ t), Real.dist_eq] at h
  linarith only [h, le_abs_self (t - -t)]

theorem busemann_sum_zero (hγ : Isometry γ) (x : X)
    (he : Tendsto (fun t : ℝ => dist x (γ t) + dist x (γ (-t)) - 2*t) atTop (𝓝 0)) :
    busemann γ x + busemann (reverseLine γ) x = 0 :=
  neg_eq_zero.mp (tendsto_nhds_unique (tendsto_busemann_excess hγ x) he)

end CheegerColding
