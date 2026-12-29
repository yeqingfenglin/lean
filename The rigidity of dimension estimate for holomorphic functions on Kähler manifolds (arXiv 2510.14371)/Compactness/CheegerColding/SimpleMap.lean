import CheegerColding.FrameCenter
import CheegerColding.EuclideanVolume

/-!
# Simple harmonic coordinates aligned to a fixed return map
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

section
variable {Y : Type*} [MetricSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) Y]

def SimpleAtCenter (o : Y) (U : Y → E) : Prop :=
  ContMDiff (𝓡 (m+1)) (𝓡 (m+1)) ∞ U ∧
  ∃ p ∈ ball o (1/32), Function.Injective (fderiv ℝ (U ∘ (chartAt E p).symm) (chartAt E p p)) ∧
    ∀ x ∈ ball o (1/4), dist p x ≤ 2 * dist (U p) (U x)

end

variable {k : ℕ → ℝ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {q : ∀ i, X i}
  {L : PointedLimit (0:EuclideanSpace ℝ (Fin (m+1))) X q}

set_option maxHeartbeats 1000000 in
theorem PointedLimit.BorelInverse.simple_map (A : L.BorelInverse)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, letI := (M i).charts
                   ∃ U : X i → E, SimpleAtCenter (q i) U ∧
                     ∀ x ∈ ball (q i) 1, dist (U x) (A.pull i x) ≤ ε := by
  have hv := euclideanUnitBallVolume_pos (m+1)
  have hl : 1 ≤ harmonicLip m := by
    rw [harmonicLip,Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨η,hη,H⟩ := simple_frame_center m hl (half_pos hv)
  let ξ := ε / ((m+1:ℕ):ℝ)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu := A.approximate_frame_close hm M hk (EuclideanSpace.basisFun (Fin (m+1)) ℝ) hη hξ
  have hvol := L.euclidean_unit_volume hm M hk
  filter_upwards [hu,hvol.eventually (lt_mem_nhds (half_lt_self hv)),
    hk.eventually (gt_mem_nhds zero_lt_one)] with i hi hvi hki
  let _ := (M i).charts
  let _ := (M i).smooth
  obtain ⟨u,hui,hclose⟩ := hi
  refine ⟨frameMap u,⟨frameMap_smooth hui.smooth,H (M i) hki.le _ hvi.le u hui⟩,?_⟩
  intro x hx
  rw [dist_eq_norm]
  have hb (a : Fin (m+1)) : |(frameMap u x - A.pull i x) a| ≤ ξ := by
    have hx' : x ∈ ball (q i) 10 := ball_subset_ball (by norm_num) hx
    change |u a x - (A.pull i x) a| ≤ ξ
    rw [← EuclideanSpace.inner_basisFun_real (Fin (m+1)) (A.pull i x) a]
    exact hclose a x hx'
  exact (norm_le_components hξ.le hb).trans_eq (mul_div_cancel₀ ε (by positivity))

end CheegerColding
