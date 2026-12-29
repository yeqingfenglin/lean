import CheegerColding.PointedLimit
import CheegerColding.BusemannLine
import CheegerColding.ProductGH

/-!
# Closed balls in pointed metric limits

Sampling maps need not preserve the boundary of a closed ball. Shortening
segments in the limit corrects both projections of the correspondence,
with no geodesic hypothesis on the approximating spaces.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric Set GromovHausdorff
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {o : Y}

/-- Move a point into a smaller concentric ball by at most the radial error. -/
theorem HasSegments.trim (hs : HasSegments Y) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    {y : Y} (hy : dist y o ≤ r+δ) : ∃ z ∈ closedBall o r, dist y z ≤ δ := by
  rcases le_or_gt (dist y o) r with h | h
  · exact ⟨y, mem_closedBall.mpr h, by rwa [dist_self]⟩
  rw [dist_comm y o] at h hy
  obtain ⟨c, h0, h1, hd⟩ := hs.unit_speed o y
  have hi : r ∈ Icc 0 (dist o y) := ⟨hr, h.le⟩
  refine ⟨c r, ?_, ?_⟩
  · have he := hd r hi 0 ⟨le_rfl, dist_nonneg⟩
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg hr] at he
    exact mem_closedBall.mpr he.le
  · have he := hd (dist o y) ⟨dist_nonneg, le_rfl⟩ r hi
    rw [h1, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.le)] at he
    linarith only [hy, he]

namespace PointedLimit

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  (L : PointedLimit o X p) {R ε : ℝ}

include L

/-- Same-radius, center-preserving correspondences of arbitrarily small
distortion. The relation matches only points of the indicated balls. -/
theorem ballCorrespondence (hs : HasSegments Y) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ C : X i → Y → Prop, BallCorrespondence (p i) o R ε C := by
  let δ := min R (ε/7)
  have hδ : 0 < δ := lt_min hR (by positivity)
  have hδR : δ ≤ R := min_le_left _ _
  have hδε : δ ≤ ε/7 := min_le_right _ _
  have hsub : closedBall o R ⊆ closedBall o (R+δ) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right hδ.le)
  filter_upwards [L.dense R hR δ hδ, L.distortion (R+δ) (by positivity) δ hδ]
    with i hn hd
  let C (x : X i) (y : Y) := x ∈ closedBall (p i) R ∧ y ∈ closedBall o R ∧
    dist x (L.sample i y) ≤ 3*δ
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨mem_closedBall_self hR.le, mem_closedBall_self hR.le,
      by rw [L.base, dist_self]; positivity⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hn x hx
    obtain ⟨y, hy, hzy⟩ := hs.trim hR.le hδ.le (mem_closedBall.mp hz)
    refine ⟨y, hy, hx, hy, ?_⟩
    rw [dist_comm] at hzx
    linarith only [hzx, hzy, (abs_le.mp (hd z hz y (hsub hy))).2,
      dist_triangle x (L.sample i z) (L.sample i y)]
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := hs.trim (sub_nonneg.mpr hδR) hδ.le
      (by rw [sub_add_cancel]; exact mem_closedBall.mp hy : dist y o ≤ R-δ+δ)
    have hz' := hsub (closedBall_subset_closedBall (sub_le_self R hδ.le) hz)
    have hzo := (abs_le.mp (hd z hz' o (hsub (mem_closedBall_self hR.le)))).2
    rw [L.base] at hzo
    have hx : L.sample i z ∈ closedBall (p i) R :=
      mem_closedBall.mpr (by linarith only [hzo, mem_closedBall.mp hz])
    refine ⟨L.sample i z, hx, hx, hy, ?_⟩
    rw [dist_comm]
    linarith only [hδ, hyz, (abs_le.mp (hd y (hsub hy) z hz')).2]
  · intro x x' y y' h h'
    have hA := dist_triangle4 x (L.sample i y) (L.sample i y') x'
    have hB := dist_triangle4 (L.sample i y) x x' (L.sample i y')
    rw [dist_comm (L.sample i y') x'] at hA
    rw [dist_comm (L.sample i y) x] at hB
    rw [abs_le]
    constructor <;> linarith only [hA, hB, h.2.2, h'.2.2, hδε,
      abs_le.mp (hd y (hsub h.2.1) y' (hsub h'.2.1))]

/-- Ordinary Gromov–Hausdorff convergence of the two compact closed
balls at each fixed positive radius. -/
theorem ghDist_tendsto [ProperSpace Y] [∀ i, ProperSpace (X i)]
    (hs : HasSegments Y) (hR : 0 < R) :
    letI : Nonempty (closedBall o R) := (nonempty_closedBall.mpr hR.le).to_subtype
    letI : ∀ i, Nonempty (closedBall (p i) R) :=
      fun _ => (nonempty_closedBall.mpr hR.le).to_subtype
    Tendsto (fun i => ghDist (closedBall (p i) R) (closedBall o R)) atTop (𝓝 0) := by
  let : Nonempty (closedBall o R) := (nonempty_closedBall.mpr hR.le).to_subtype
  let : ∀ i, Nonempty (closedBall (p i) R) :=
    fun _ => (nonempty_closedBall.mpr hR.le).to_subtype
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [L.ballCorrespondence hs hR hε] with i hi
  obtain ⟨C, hC⟩ := hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold ghDist; exact dist_nonneg)]
  exact hC.ghDist_le.trans_lt (half_lt_self hε)

end PointedLimit
end CheegerColding
