import CheegerColding.EuclideanPoles

/-!
# Heights of a prescribed, fixed family of poles near Euclidean space
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] {v : V} {δ : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit (0:V) X p}

def poleScale (δ : ℝ) := 7 + 6^2 / (δ/4)

theorem poleScale_gt (hδ : 0 < δ) : 6 < poleScale δ := by
  unfold poleScale
  linarith [show (0:ℝ) < 6^2 / (δ/4) by positivity]

theorem PointedLimit.BorelInverse.prescribed_pole (A : L.BorelInverse)
    (hv : ‖v‖ = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ i in atTop, ∀ z ∈ ball (p i) 5,
      |poleScale δ - dist z (L.sample i (poleScale δ • v)) - inner ℝ (A.pull i z) v| ≤ δ/2 := by
  let t := poleScale δ
  have ht : 6 < t := poleScale_gt hδ
  have hp : 0 < t := by linarith
  let a := t • v
  have ha : a ∈ closedBall (0:V) t :=
    mem_closedBall.mpr (by simp [a,norm_smul,hv,abs_of_pos hp])
  have he : 6^2 ≤ (δ/4) * (t-6) := by
    rw [mul_comm (δ/4),← div_le_iff₀ (by positivity)]
    unfold t poleScale
    linarith
  filter_upwards [A.grows.eventually (eventually_ge_atTop 5),
    A.tracks t hp (δ/4) (by positivity)] with i hi hA z hz
  have h := hA z (closedBall_subset_closedBall hi (ball_subset_closedBall hz))
  have h₀ := h 0 (mem_closedBall_self hp.le)
  rw [L.base,dist_zero_right] at h₀
  have hx : ‖A.pull i z‖ ≤ 6 := by
    linarith only [(abs_le.mp h₀).2,mem_ball.mp hz,hδ']
  have h₁ := abs_le.mp (h a ha)
  have h₂ := abs_le.mp (euclidean_height_error hv hx ht (by positivity) he)
  change |t - dist z (L.sample i a) - inner ℝ (A.pull i z) v| ≤ _
  rw [abs_le]
  unfold a at *
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end CheegerColding
