import CheegerColding.PointedGH
import CheegerColding.LinePoles

/-!
# From pointed ball correspondences to a single sampling sequence

No geodesic or compactness hypotheses are needed for this direction.
A diagonal choice makes the working radii increase to infinity while the
distortion decreases to zero.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric Set
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {o : Y}

/-- Select a basepoint-preserving map from a pointed correspondence.
A recovered point has radial error at most the distortion. -/
theorem BallCorrespondence.exists_sample {X : Type*} [MetricSpace X] {p : X}
    {R δ : ℝ} {C : X → Y → Prop} (h : BallCorrespondence p o R δ C) :
    ∃ f : Y → X, f o = p ∧
      (∀ y ∈ closedBall o R, ∀ z ∈ closedBall o R,
        |dist (f y) (f z) - dist y z| ≤ δ) ∧
      ∀ x ∈ closedBall p R, ∃ y ∈ closedBall o R,
        dist y o ≤ dist x p + δ ∧ dist (f y) x ≤ δ := by
  have hsel (y : Y) : ∃ x : X, (y = o → x = p) ∧ (y ∈ closedBall o R → C x y) := by
    by_cases he : y = o
    · exact ⟨p, fun _ => rfl, fun _ => he.symm ▸ h.center⟩
    by_cases hy : y ∈ closedBall o R
    · obtain ⟨x, _, hx⟩ := h.right y hy
      exact ⟨x, fun e => (he e).elim, fun _ => hx⟩
    · exact ⟨p, fun _ => rfl, fun e => (hy e).elim⟩
  choose f hf0 hf using hsel
  refine ⟨f, hf0 o rfl, fun y hy z hz => h.distortion (hf y hy) (hf z hz), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h.left x hx
  have hr := (abs_le.mp (h.distortion hxy h.center)).1
  have hd := (abs_le.mp (h.distortion (hf y hy) hxy)).2
  rw [dist_self, sub_zero] at hd
  exact ⟨y, hy, by linarith only [hr], hd⟩

namespace PointedLimit

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}

/-- Arbitrarily accurate pointed correspondences at each fixed radius
give one family of approximation maps valid at all fixed radii. -/
theorem of_ballCorrespondence
    (h : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ C : X i → Y → Prop, BallCorrespondence (p i) o R ε C) :
    Nonempty (PointedLimit o X p) := by
  obtain ⟨n, hn, he⟩ := diagonal_choice (fun i j =>
    ∃ C : X i → Y → Prop, BallCorrespondence (p i) o ((j : ℝ) + 1)
      (1 / ((j : ℝ) + 1)) C) (fun j => h _ (by positivity) _ (by positivity))
  let S i := (n i : ℝ) + 1
  let δ i := 1 / S i
  let P (i : ℕ) := ∃ C : X i → Y → Prop, BallCorrespondence (p i) o (S i) (δ i) C
  have hS : Tendsto S atTop atTop := by
    apply tendsto_atTop_mono (fun i => (lt_add_one (n i : ℝ)).le)
    exact tendsto_natCast_atTop_atTop.comp hn
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have hchoose (i : ℕ) : ∃ f : Y → X i, f o = p i ∧ (P i →
      (∀ y ∈ closedBall o (S i), ∀ z ∈ closedBall o (S i),
        |dist (f y) (f z) - dist y z| ≤ δ i) ∧
      ∀ x ∈ closedBall (p i) (S i), ∃ y ∈ closedBall o (S i),
        dist y o ≤ dist x (p i) + δ i ∧ dist (f y) x ≤ δ i) := by
    by_cases hi : P i
    · obtain ⟨C, hC⟩ := hi
      obtain ⟨f, hf0, hf⟩ := hC.exists_sample
      exact ⟨f, hf0, fun _ => hf⟩
    · exact ⟨fun _ => p i, rfl, fun h => (hi h).elim⟩
  choose f hf0 hf using hchoose
  refine ⟨⟨f, hf0, ?_, ?_⟩⟩
  · intro R _ ε hε
    filter_upwards [he, hS.eventually (eventually_ge_atTop R),
      hδ.eventually (eventually_lt_nhds hε)] with i hi hRi hεi
    intro x hx y hy
    exact ((hf i hi).1 x (closedBall_subset_closedBall hRi hx)
      y (closedBall_subset_closedBall hRi hy)).trans hεi.le
  · intro R _ ε hε
    filter_upwards [he, hS.eventually (eventually_ge_atTop R),
      hδ.eventually (eventually_lt_nhds hε)] with i hi hRi hεi
    intro z hz
    obtain ⟨y, _, hy, hd⟩ := (hf i hi).2 z (closedBall_subset_closedBall hRi hz)
    exact ⟨y, mem_closedBall.mpr (hy.trans (add_le_add (mem_closedBall.mp hz) hεi.le)),
      hd.trans hεi.le⟩

/-- On a geodesic limit, the sampling and pointed correspondence
formulations are equivalent. -/
theorem iff_ballCorrespondence (hs : HasSegments Y) :
    Nonempty (PointedLimit o X p) ↔ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ C : X i → Y → Prop, BallCorrespondence (p i) o R ε C := by
  exact ⟨fun ⟨L⟩ _ hR _ hε => L.ballCorrespondence hs hR hε, of_ballCorrespondence⟩

/-- The same equivalence for proper limits of geodesic sources, without
assuming beforehand that the limit is geodesic. -/
theorem iff_ballCorrespondence_of_sources [ProperSpace Y] (hs : ∀ i, HasSegments (X i)) :
    Nonempty (PointedLimit o X p) ↔ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ C : X i → Y → Prop, BallCorrespondence (p i) o R ε C := by
  exact ⟨fun ⟨L⟩ _ hR _ hε => L.ballCorrespondence (L.hasSegments hs) hR hε,
    of_ballCorrespondence⟩

end PointedLimit
end CheegerColding
