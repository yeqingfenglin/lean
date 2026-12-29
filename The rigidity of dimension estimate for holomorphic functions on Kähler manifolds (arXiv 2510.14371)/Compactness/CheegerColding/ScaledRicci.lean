import CheegerColding.PointedGHRicci
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric
import PoincareLib.Geometry.Riemannian.Normalization.Scaling.Distance
import PoincareLib.Geometry.Riemannian.Normalization.Scaling.Curvature
import PoincareLib.Geometry.Riemannian.Normalization.Scaling.Measure

/-!
# Rescaling a complete Ricci model

Divide distances by r and multiply the quadratic form by r⁻². The
Levi-Civita connection and the covariant Ricci tensor are unchanged.
The original topology and Borel structure are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.RicciModel

open Metric
open scoped ENNReal

universe u

variable {m : ℕ} {k : ℝ} {X : Type u} [d : MetricSpace X] (M : RicciModel m k X)
  (r : Ioi (0:ℝ))

@[reducible] def scaledSpace (M : RicciModel m k X) (r : Ioi (0:ℝ)) : MetricSpace X := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  exact (rescaledMetric M.g (r.val⁻¹ ^ 2) (pow_pos (inv_pos.mpr r.property) _)).toMetricSpace

theorem scaled_dist (x y : X) :
    @dist X (M.scaledSpace r).toPseudoMetricSpace.toDist x y = dist x y / r.val := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  have hr : 0 < r.val := r.property
  unfold scaledSpace
  rw [RiemannianMetric.toMetricSpace_dist,rescaledMetric_edist,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sqrt_sq (by positivity),M.intrinsic]
  exact (div_eq_inv_mul _ _).symm

/-- Completeness follows from compactness of the same closed balls with
the original radii multiplied by r. -/
theorem scaled_proper : letI := M.scaledSpace r; ProperSpace X := by
  let _ : ProperSpace X := M.proper
  have hh (x : X) (s : ℝ) : IsCompact (closedBall x (s*r.val)) := isCompact_closedBall _ _
  have hset (x : X) (s : ℝ) :
      (letI := M.scaledSpace r; closedBall x s) = closedBall x (s*r.val) := by
    ext y
    change @dist X (M.scaledSpace r).toPseudoMetricSpace.toDist y x ≤ s ↔ dist y x ≤ s*r.val
    rw [M.scaled_dist r,div_le_iff₀ r.property]
  let _ := M.scaledSpace r
  constructor
  intro x s
  rw [hset]
  exact hh x s

def rescale : @RicciModel m (k*r.val) X (M.scaledSpace r) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  have hr : 0 < r.val := r.property
  have hc := pow_pos (inv_pos.mpr hr) 2
  let G := rescaledMetric M.g (r.val⁻¹ ^ 2) hc
  let D := rescaledMetric_connection M.g M.D (r.val⁻¹ ^ 2) hc
  have hcomplete : MetricComplete G := by
    have hproper := M.scaled_proper r
    let _ := M.scaledSpace r
    let _ : ProperSpace X := hproper
    exact (inferInstance : CompleteSpace X)
  refine @RicciModel.mk m (k*r.val) X (M.scaledSpace r) M.connected M.charts M.smooth G D
    hcomplete (fun _ _ => rfl) (mul_nonneg M.nonneg hr.le) ?_
  intro x v
  dsimp only [D,G]
  rw [rescaledMetric_ricci,rescaledMetric_inner]
  convert M.ricci x v using 1
  field_simp

def volume [MeasurableSpace X] [BorelSpace X] (A : RicciModel m k X) : Measure X := by
  let _ := A.charts
  let _ := A.smooth
  exact A.g.volumeMeasure

theorem rescale_volume [MeasurableSpace X] [BorelSpace X] :
    @volume m (k*r.val) X (M.scaledSpace r) _ (inferInstance : BorelSpace X) (M.rescale r) =
      ENNReal.ofReal (r.val⁻¹)^(m+1) • M.volume := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  have hr : 0 < r.val := r.property
  change (rescaledMetric M.g (r.val⁻¹ ^ 2) (by positivity)).volumeMeasure = _
  rw [rescaledMetric_volumeMeasure,Real.sqrt_sq (by positivity)]
  rfl

/-- A formulation allowing simultaneous choice across arbitrarily many
scales without competing metric instances on the same type. -/
theorem exists_rescaling (M : RicciModel m k X) (r : Ioi (0:ℝ)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : RicciModel m (k*r.val) Z) (e : X ≃ Z),
      ∀ x y, dist (e x) (e y) = dist x y / r.val :=
  ⟨X,M.scaledSpace r,M.rescale r,Equiv.refl X,M.scaled_dist r⟩

end CheegerColding.RicciModel
