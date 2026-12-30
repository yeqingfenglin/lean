import Applications.ConePotentialUniform
import CheegerColding.ScaledVolume

/-!
# Normalized torsion tests at every sufficiently large scale

The Bishop–Gromov ratio converges to a positive constant. After rescaling
by any diverging sequence the volumes of all fixed balls therefore have
the Euclidean power law, with the same coefficient for all radii.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

variable (M : RicciModel m 0 X)

private def setZero {k : ℝ} (N : RicciModel m k X) (hk : k = 0) :
    RicciModel m 0 X := by
  refine @RicciModel.mk m 0 X _ N.connected N.charts N.smooth
    N.g N.D N.complete N.intrinsic le_rfl ?_
  intro x v
  simpa only [hk] using N.ricci x v

def scaled (r : Ioi (0:ℝ)) : @RicciModel m 0 X (M.scaledSpace r) :=
  @setZero m X (M.scaledSpace r) _ (M.rescale r) (zero_mul _)

/-- The metric used to measure balls and their gradients is divided by
the scale in this proposition. -/
def AtScale (r : Ioi (0:ℝ)) (p : X) (δ : ℝ) : Prop :=
  @Normalized m X (M.scaledSpace r) _ (inferInstance : BorelSpace X)
    (scaled M r) p δ

theorem along_scales (hm : 0 < m) {p : X} (hc : 0 < BlowDown.asymptoticRatio M p)
    {δ : ℝ} (hδ : 0 < δ) {r : ℕ → Ioi (0:ℝ)}
    (hr : Tendsto (fun i => (r i).val) atTop atTop) :
    ∀ᶠ i in atTop, AtScale M (r i) p δ := by
  obtain ⟨η,hη,happrox⟩ := normalization_tolerance hm hδ
  have hv (s : ℝ) (hs : 0 < s) :
      Tendsto (fun i => 1 * (@RicciModel.volume m 0 X (M.scaledSpace (r i)) _
        (inferInstance : BorelSpace X) (scaled M (r i))).real
          (letI := M.scaledSpace (r i); ball p s))
        atTop (𝓝 (BlowDown.asymptoticRatio M p * s^(m+1))) := by
    have ht := ((BlowDown.ratio_tendsto M p).comp
      (hr.const_mul_atTop hs)).mul_const (s^(m+1))
    refine ht.congr (fun i => ?_)
    rw [one_mul]
    apply Eq.trans _ (M.scaled_ball_volume (r i) p s).symm
    change M.volume.real (ball p (s*(r i).val)) / (s*(r i).val)^(m+1) * s^(m+1) = _
    rw [mul_pow]
    field_simp
  have he := @quadratic_approximation m (fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (BlowDown.asymptoticRatio M p) 64 2 (fun _ => X)
    (fun i => M.scaledSpace (r i)) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => p) hm (fun i => scaled M (r i)) tendsto_const_nhds (fun _ => one_pos)
    hc hv (by norm_num) (by norm_num) η hη
  filter_upwards [he] with i hi
  obtain ⟨ε,F,hF,htor,hmean⟩ := hi
  exact @happrox X (M.scaledSpace (r i)) _ (inferInstance : BorelSpace X) (scaled M (r i)) p ε F hF htor hmean

end CheegerColding.ConePotential
