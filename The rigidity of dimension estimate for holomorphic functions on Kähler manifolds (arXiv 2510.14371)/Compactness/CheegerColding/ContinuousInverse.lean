import CheegerColding.ContinuousCoordinates
import CheegerColding.PointedLimit

/-!
# Continuous return maps into an ambient Euclidean space

For an isometrically embedded limit, the map tracks distances to every
sample on the ball and stays uniformly near the image.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {m : ℕ} {Y : Type*} [MetricSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i} {R ε : ℝ}

theorem PointedLimit.continuous_inverse (L : PointedLimit o X p)
    {g : Y → EuclideanSpace ℝ (Fin (m+1))} (hg : Isometry g) (hr : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ F : X i → EuclideanSpace ℝ (Fin (m+1)), Continuous F ∧
      ∀ x ∈ closedBall (p i) R, (∃ z, dist (F x) (g z) ≤ ε) ∧
        ∀ y ∈ closedBall o R, |dist (F x) (g y) - dist x (L.sample i y)| ≤ ε := by
  let n := ((m+1:ℕ):ℝ)
  let t := ε / (3*n+2)
  have hn : 0 < n := by unfold n; positivity
  have ht : 0 < t := by unfold t; positivity
  have hε' : n * (3*t) + 2*t = ε := by
    rw [show n*(3*t)+2*t=(3*n+2)*t by ring]
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [L.distortion (R+t) (add_pos hr ht) t ht,L.dense R hr t ht] with i hd ha
  let B := closedBall (p i) R
  let _ : Nonempty B := ⟨⟨p i,mem_closedBall_self hr.le⟩⟩
  choose z hz hx using fun x : B => ha x x.property
  have hb (x y : B) : dist (g (z x)) (g (z y)) ≤ dist x.val y.val + 3*t := by
    rw [hg.dist_eq]
    linarith only [(abs_le.mp (hd _ (hz x) _ (hz y))).1,hx x,hx y,
      dist_triangle (L.sample i (z x)) x.val (L.sample i (z y)),
      dist_triangle_right x.val (L.sample i (z y)) y.val]
  obtain ⟨F,hF,hclose⟩ := continuous_euclidean_error (z := fun x : B => x.val)
    (g := g ∘ z) (by positivity : 0 ≤ 3*t) hb
  refine ⟨F,hF,fun x h => ?_⟩
  let u : B := ⟨x,h⟩
  have hu : dist (F x) (g (z u)) ≤ n*(3*t) := hclose u
  refine ⟨⟨z u,by linarith only [hu,hε',ht]⟩,?_⟩
  intro y hy
  have hy' := closedBall_subset_closedBall (le_add_of_nonneg_right ht.le) hy
  have h₁ := abs_dist_sub_le (F x) (g (z u)) (g y)
  rw [hg.dist_eq] at h₁
  have h₂ := abs_dist_sub_le (L.sample i (z u)) x (L.sample i y)
  have h₃ : dist (L.sample i (z u)) x ≤ t := hx u
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp (hd _ (hz u) _ hy'),
    h₃,hu,hε']

end CheegerColding