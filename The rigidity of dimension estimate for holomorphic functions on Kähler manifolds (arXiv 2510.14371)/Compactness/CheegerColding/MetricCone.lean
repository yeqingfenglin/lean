import CheegerColding.ConeDistance

/-!
# The Euclidean metric cone over a metric space

The vertex is a single point. Other points have a positive radius
and a direction. Angular distances are truncated at π so the cone is
defined for an arbitrary metric space, including the empty space.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

inductive MetricCone (Z : Type*) where
  | vertex
  | point (r : ℝ) (hr : 0 < r) (z : Z)

namespace MetricCone

variable {Z : Type*}

def radius : MetricCone Z → ℝ
  | vertex => 0
  | point r _ _ => r

theorem radius_nonneg (x : MetricCone Z) : 0 ≤ x.radius := by
  cases x with
  | vertex => exact le_rfl
  | point _ hr _ => exact hr.le

def atRadius (r : ℝ) (z : Z) : MetricCone Z :=
  if h : 0 < r then point r h z else vertex

@[simp] theorem atRadius_zero (z : Z) : atRadius 0 z = vertex := by simp [atRadius]

@[simp] theorem atRadius_pos {r : ℝ} (hr : 0 < r) (z : Z) :
    atRadius r z = point r hr z := by simp [atRadius,hr]

variable [MetricSpace Z]

def angle : MetricCone Z → MetricCone Z → ℝ
  | point _ _ u, point _ _ v => min π (dist u v)
  | _, _ => π

theorem angle_nonneg (x y : MetricCone Z) : 0 ≤ angle x y := by
  cases x <;> cases y <;> simp [angle,pi_pos.le,dist_nonneg]

theorem angle_le_pi (x y : MetricCone Z) : angle x y ≤ π := by
  cases x <;> cases y <;> simp [angle]

theorem angle_comm (x y : MetricCone Z) : angle x y = angle y x := by
  cases x <;> cases y <;> simp [angle,dist_comm]

theorem angle_triangle (x y z : MetricCone Z) : angle x z ≤ angle x y + angle y z := by
  cases y with
  | vertex =>
    have he : angle x vertex = π := by cases x <;> rfl
    exact (angle_le_pi x z).trans (he.symm.le.trans (le_add_of_nonneg_right (angle_nonneg _ _)))
  | point s hs v =>
    cases x with
    | vertex => exact le_add_of_nonneg_right (angle_nonneg _ _)
    | point r hr u =>
      cases z with
      | vertex => exact le_add_of_nonneg_left (angle_nonneg _ _)
      | point t ht w =>
        change min π (dist u w) ≤ min π (dist u v) + min π (dist v w)
        rcases le_total π (dist u v) with h|h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min pi_pos.le dist_nonneg))
        rw [min_eq_right h]
        rcases le_total π (dist v w) with h'|h'
        · rw [min_eq_left h']
          exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
        rw [min_eq_right h']
        exact (min_le_right _ _).trans (dist_triangle _ _ _)

private theorem eq_of_zero (x y : MetricCone Z)
    (h : coneDistance x.radius y.radius (angle x y) = 0) : x = y := by
  have he : x.radius = y.radius := by
    have hu := coneDistance_mono x.radius_nonneg y.radius_nonneg le_rfl
      (angle_le_pi x y) (angle_nonneg x y)
    rw [coneDistance_zero,h,abs_nonpos_iff,sub_eq_zero] at hu
    exact hu
  cases x with
  | vertex =>
    cases y with
    | vertex => rfl
    | point s hs v => exact (hs.ne he).elim
  | point r hr u =>
    cases y with
    | vertex => exact (hr.ne' he).elim
    | point s hs v =>
      change r = s at he
      subst s
      suffices u = v by subst v; rfl
      by_contra hn
      have ht := coneDistance_strict hr hr le_rfl (min_le_left _ _)
        (lt_min pi_pos (dist_pos.mpr hn))
      rw [coneDistance_zero,sub_self,abs_zero] at ht
      exact ht.ne h.symm

instance : MetricSpace (MetricCone Z) where
  dist x y := coneDistance x.radius y.radius (angle x y)
  dist_self x := by
    cases x <;> simp [radius,angle,min_eq_right pi_pos.le]
  dist_comm x y := by rw [coneDistance_comm,angle_comm]
  dist_triangle x y z := coneDistance_triangle x.radius_nonneg y.radius_nonneg z.radius_nonneg
    (angle_le_pi _ _) (angle_nonneg _ _) (angle_le_pi _ _) (angle_nonneg _ _)
    (angle_le_pi _ _) (angle_triangle _ _ _)
  eq_of_dist_eq_zero := fun {x y} => eq_of_zero x y

theorem dist_def (x y : MetricCone Z) :
    dist x y = coneDistance x.radius y.radius (angle x y) := rfl

@[simp] theorem dist_vertex (x : MetricCone Z) : dist x vertex = x.radius := by
  rw [dist_def,show radius (vertex : MetricCone Z) = 0 from rfl,
    coneDistance_zero_right,abs_of_nonneg x.radius_nonneg]

@[simp] theorem vertex_dist (x : MetricCone Z) : dist vertex x = x.radius := by
  rw [dist_comm,dist_vertex]

theorem dist_atRadius {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (u v : Z) :
    dist (atRadius r u) (atRadius s v) = coneDistance r s (min π (dist u v)) := by
  rcases hr.eq_or_lt with rfl|hr
  · rcases hs.eq_or_lt with rfl|hs
    · simp
    · simp [atRadius_pos hs,radius,abs_of_pos hs]
  rcases hs.eq_or_lt with rfl|hs
  · simp [atRadius_pos hr,radius,abs_of_pos hr]
  rw [atRadius_pos hr,atRadius_pos hs]
  rfl

end MetricCone

end CheegerColding