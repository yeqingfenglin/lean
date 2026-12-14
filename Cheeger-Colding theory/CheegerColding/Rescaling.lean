import CheegerColding.PointedLimit

/-! # Metric rescalings by positive radii -/

noncomputable section
set_option autoImplicit false
open Metric Set Filter
open scoped Topology
namespace CheegerColding

/-- A copy with all distances divided by the positive scale r. -/
structure Rescaling (Y : Type*) (r : Set.Ioi (0:ℝ)) where
  val : Y

namespace Rescaling
variable {Y : Type*} [MetricSpace Y] {r : Set.Ioi (0:ℝ)}

instance : MetricSpace (Rescaling Y r) where
  dist x y := dist x.val y.val / r.val
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) r.property.le
  eq_of_dist_eq_zero {x y} h := by
    have he : x.val = y.val :=
      dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right r.property.ne')
    cases x; cases y; exact congrArg Rescaling.mk he

theorem dist_eq (x y : Rescaling Y r) : dist x y = dist x.val y.val / r.val := rfl

theorem hasSegments (hs : HasSegments Y) (r : Set.Ioi (0:ℝ)) :
    HasSegments (Rescaling Y r) := by
  intro x y
  obtain ⟨σ,h₀,h₁,hσ⟩ := hs x.val y.val
  refine ⟨fun t => ⟨σ t⟩,congrArg Rescaling.mk h₀,congrArg Rescaling.mk h₁,?_⟩
  intro s hs t ht
  change dist (σ s) (σ t) / r.val = dist s t * (dist x.val y.val / r.val)
  rw [hσ s hs t ht, mul_div_assoc]

end Rescaling

/-- A pointed metric tangent. No conical structure is asserted. -/
structure TangentAt {Y : Type*} [MetricSpace Y] (z : Y)
    {T : Type*} [MetricSpace T] (v : T) where
  scale : ℕ → Set.Ioi (0:ℝ)
  vanishes : Tendsto (fun i => (scale i).val) atTop (𝓝 0)
  limit : PointedLimit v (fun i => Rescaling Y (scale i)) (fun _ => ⟨z⟩)

end CheegerColding
