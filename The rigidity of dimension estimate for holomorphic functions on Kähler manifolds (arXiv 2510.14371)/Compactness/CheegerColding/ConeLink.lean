import CheegerColding.RadialModel

/-!
# The metric link and its angular distance

Only the radial cosine identity and extendibility at the center are
used. The link is compact when the ambient metric is proper.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {Y : Type*} [MetricSpace Y] {o : Y}

structure ConeLink {o : Y} (_h : RadialCone o) where
  val : Y
  unit : dist o val = 1

namespace ConeLink

variable {h : RadialCone o}

theorem angle_triangle (u v w : ConeLink h) :
    unitAngle u.val w.val ≤ unitAngle u.val v.val + unitAngle v.val w.val := by
  apply angle_triangle_of_radial (arccos_nonneg _) (arccos_nonneg _) (arccos_le_pi _)
  intro t ht
  obtain ⟨x,hx⟩ := h.exists_onRadius v.unit ht.1
  have hi := dist_triangle u.val x w.val
  rwa [(unit_onRadius u.unit).dist_eq (unit_onRadius w.unit) h.cosine,
    (unit_onRadius u.unit).dist_eq hx h.cosine,hx.dist_eq (unit_onRadius w.unit) h.cosine] at hi

theorem val_injective : Function.Injective (fun u : ConeLink h => u.val) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ he
  change u = v at he
  subst v
  rfl

instance : MetricSpace (ConeLink h) where
  dist u v := unitAngle u.val v.val
  dist_self u := by simp [unitAngle]
  dist_comm u v := by rw [unitAngle,unitAngle,dist_comm]
  dist_triangle := angle_triangle
  eq_of_dist_eq_zero := by
    intro u v he
    have h₀ := cos_unitAngle u.unit v.unit
    rw [he,cos_zero] at h₀
    exact val_injective (dist_eq_zero.mp (by nlinarith only [h₀]))

theorem dist_def (u v : ConeLink h) : dist u v = unitAngle u.val v.val := rfl

theorem dist_le_pi (u v : ConeLink h) : dist u v ≤ π := arccos_le_pi _

theorem cos_dist (u v : ConeLink h) :
    cos (dist u v) = 1 - dist u.val v.val ^ 2/2 := cos_unitAngle u.unit v.unit

theorem dist_val (u v : ConeLink h) :
    dist u.val v.val = coneDistance 1 1 (dist u v) :=
  (unit_onRadius u.unit).dist_eq (unit_onRadius v.unit) h.cosine

instance [ProperSpace Y] : CompactSpace (ConeLink h) := by
  let _ : CompactSpace (sphere o 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f : sphere o 1 → ConeLink h := fun x => ⟨x.val,by
    rw [dist_comm]; exact mem_sphere.mp x.property⟩
  have hf : Continuous f := by
    rw [continuous_iff_continuous_dist]
    change Continuous fun p : sphere o 1 × sphere o 1 =>
      arccos (1 - dist p.1.val p.2.val ^ 2/2)
    fun_prop
  have hs : Function.Surjective f :=
    fun u => ⟨⟨u.val,mem_sphere.mpr ((dist_comm _ _).trans u.unit)⟩,rfl⟩
  exact ⟨by simpa only [image_univ,hs.range_eq] using isCompact_univ.image hf⟩

def toPoint (h : RadialCone o) : MetricCone (ConeLink h) → Y
  | .vertex => o
  | .point _ hr u => (h.exists_onRadius u.unit hr.le).choose

theorem onRadius_point (u : ConeLink h) {r : ℝ} (hr : 0 < r) :
    OnRadius o u.val r (toPoint h (.point r hr u)) :=
  (h.exists_onRadius u.unit hr.le).choose_spec

theorem toPoint_isometry (h : RadialCone o) : Isometry (toPoint h) := by
  apply Isometry.of_dist_eq
  intro x y
  cases x with
  | vertex =>
    cases y with
    | vertex => exact (dist_self _).trans (dist_self _).symm
    | point s hs v =>
      rw [MetricCone.vertex_dist]
      exact (onRadius_point v hs).length
  | point r hr u =>
    cases y with
    | vertex =>
      rw [MetricCone.dist_vertex,dist_comm]
      exact (onRadius_point u hr).length
    | point s hs v =>
      rw [MetricCone.dist_def]
      change _ = coneDistance r s (min π (dist u v))
      rw [min_eq_right (dist_le_pi _ _)]
      exact (onRadius_point u hr).dist_eq (onRadius_point v hs) h.cosine

theorem toPoint_surjective (h : RadialCone o) : Function.Surjective (toPoint h) := by
  intro x
  by_cases hx : x = o
  · exact ⟨.vertex,hx.symm⟩
  obtain ⟨u,hu⟩ := h.exists_direction hx
  let v : ConeLink h := ⟨u,hu.unit⟩
  have hr := dist_pos.mpr (Ne.symm hx)
  exact ⟨.point _ hr v,(onRadius_point v hr).unique hu h.cosine⟩

end ConeLink

def RadialCone.isometry (h : RadialCone o) : MetricCone (ConeLink h) ≃ᵢ Y :=
  ⟨Equiv.ofBijective _ ⟨(ConeLink.toPoint_isometry h).injective,ConeLink.toPoint_surjective h⟩,
    ConeLink.toPoint_isometry h⟩

@[simp] theorem RadialCone.isometry_vertex (h : RadialCone o) :
    h.isometry .vertex = o := rfl

universe u

/-- A pointed isometry from a Euclidean cone over a compact metric link
with diameter at most π. -/
def IsMetricCone {T : Type u} [MetricSpace T] (v : T) : Prop :=
  ∃ (Z : Type u) (_ : MetricSpace Z), CompactSpace Z ∧
    (∀ z w : Z, dist z w ≤ π) ∧ ∃ e : MetricCone Z ≃ᵢ T, e .vertex = v

theorem RadialCone.metric_cone [ProperSpace Y] (h : RadialCone o) : IsMetricCone o :=
  ⟨ConeLink h,inferInstance,inferInstance,ConeLink.dist_le_pi,h.isometry,h.isometry_vertex⟩

end CheegerColding