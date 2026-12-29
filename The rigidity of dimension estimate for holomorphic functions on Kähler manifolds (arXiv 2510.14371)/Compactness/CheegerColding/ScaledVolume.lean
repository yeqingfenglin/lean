import CheegerColding.ScaledRicci
import CheegerColding.BishopGromov

/-!
# Ball volumes under a smooth homothety

Transport both the metric space and the Riemannian volume, with the
original Borel structure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.RicciModel

universe u
variable {m : ℕ} {k : ℝ} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (M : RicciModel m k X) (r : Ioi (0:ℝ))

theorem scaled_ball_volume (p : X) (R : ℝ) :
    (@volume m (k*r.val) X (M.scaledSpace r) _ (inferInstance : BorelSpace X) (M.rescale r)).real
      (letI := M.scaledSpace r; ball p R) = M.volume.real (ball p (R*r.val)) / r.val^(m+1) := by
  have heq : (letI := M.scaledSpace r; ball p R) = ball p (R*r.val) := by
    ext x
    change @dist X (M.scaledSpace r).toPseudoMetricSpace.toDist x p < R ↔ dist x p < R*r.val
    rw [M.scaled_dist r,div_lt_iff₀ r.property]
  have hr : 0 < r.val := r.property
  rw [heq,M.rescale_volume r,Measure.real,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),inv_pow,div_eq_inv_mul]
  rfl

theorem exists_volume_rescaling (M : RicciModel m k X) (r : Ioi (0:ℝ)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
        (N : RicciModel m (k*r.val) Z) (e : X ≃ Z),
      (∀ x y, dist (e x) (e y) = dist x y / r.val) ∧
      ∀ p : X, ∀ R : ℝ, N.volume.real (ball (e p) R) =
        M.volume.real (ball p (R*r.val)) / r.val^(m+1) :=
  ⟨X,M.scaledSpace r,inferInstance,(inferInstance : BorelSpace X),M.rescale r,Equiv.refl X,
    M.scaled_dist r,M.scaled_ball_volume r⟩

end CheegerColding.RicciModel
