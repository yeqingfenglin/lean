import KahlerRigidity.CheegerColding.Diagonal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measurable reverse maps for Euclidean blow-downs

For each source point choose the first point of a countable dense sequence
that nearly minimizes the larger of the distance error and the radial excess.
The comparison maps out of the model need not be measurable. Each candidate
only involves a distance to a fixed sample point, so its cost is continuous.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter Metric TopologicalSpace
open scoped Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A measurable approximate minimizer for a countable list of continuous costs. -/
private theorem measurable_index (cost : X → ℕ → ℝ)
    (hc : ∀ j, Continuous (fun x => cost x j)) (hn : ∀ x j, 0 ≤ cost x j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : X → ℕ, Measurable a ∧ ∀ x j, cost x (a x) ≤ cost x j + ε := by
  classical
  let good := fun (x : X) (i : ℕ) => ∀ j, cost x i ≤ cost x j + ε
  have hex (x : X) : ∃ i, good x i := by
    let S := Set.range (cost x)
    have hb : BddBelow S := ⟨0, Set.forall_mem_range.mpr (hn x)⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (cost x))
      (show sInf S < sInf S + ε from lt_add_of_pos_right _ hε)
    exact ⟨i, fun j => hi.le.trans (add_le_add_left (csInf_le hb (Set.mem_range_self j)) _)⟩
  refine ⟨fun x => Nat.find (hex x), measurable_find hex ?_, fun x => Nat.find_spec (hex x)⟩
  intro i
  simp only [good, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (isClosed_le (hc i) ((hc j).add continuous_const)).measurableSet

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- A single sequence of measurable coordinate maps works at all finite
radii and all positive tolerances. The norm bound prevents a point outside
the controlled region of a comparison map from being chosen. -/
theorem measurable_projections (D : BlowDown X (0 : E)) :
    ∃ coord : ℕ → X → E, (∀ i, Measurable (coord i)) ∧
      ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
        ∀ y : X, dist (D.center i) y ≤ D.scale i * R →
          ‖coord i y‖ ≤ R + 1 ∧ dist y (D.sample i (coord i y)) < D.scale i * δ := by
  let z := denseSeq E
  let cost := fun (i : ℕ) (x : X) (j : ℕ) =>
    max (dist x (D.sample i (z j)) / D.scale i)
      (‖z j‖ - dist x (D.center i) / D.scale i)
  have hc (i j : ℕ) : Continuous (fun x => cost i x j) := by
    unfold cost
    fun_prop
  have hn (i : ℕ) (x : X) (j : ℕ) : 0 ≤ cost i x j :=
    le_max_of_le_left (div_nonneg dist_nonneg (D.pos i).le)
  have selectIndex (i : ℕ) :=
    measurable_index (cost i) (hc i) (hn i) (1 / ((i : ℝ)+1)) (by positivity)
  choose a ha hmin using selectIndex
  refine ⟨fun i => z ∘ a i, fun i => (measurable_of_countable z).comp (ha i), ?_⟩
  intro R hR δ hδ
  let ε := min 1 δ / 4
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : 4*ε ≤ 1 := by unfold ε; linarith [min_le_left (1 : ℝ) δ]
  have hεδ : 4*ε ≤ δ := by unfold ε; linarith [min_le_right (1 : ℝ) δ]
  filter_upwards [D.approx (R+1) (by positivity) ε hε,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hi hi'
  intro x hx
  have hr := D.pos i
  have hx' : dist x (D.center i) / D.scale i ≤ R := by
    rwa [div_le_iff₀ hr, dist_comm, mul_comm]
  obtain ⟨b, hb, he⟩ := hi.dense x (hx'.trans (le_add_of_nonneg_right zero_le_one))
  change dist b 0 ≤ dist x (D.center i) / D.scale i + ε at hb
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) b ε hε
  change dist b (z j) < ε at hj
  have hz : dist (z j) 0 ≤ dist x (D.center i) / D.scale i + 2*ε := by
    linarith only [hb, hj, dist_triangle_left (z j) 0 b, dist_comm b (z j), dist_comm 0 b]
  have hu := (abs_le.mp (hi.distortion b (z j) (by linarith) (by linarith))).2
  have hu' := div_le_div_of_nonneg_right
    (dist_triangle x (D.sample i b) (D.sample i (z j))) hr.le
  rw [add_div] at hu'
  rw [dist_zero_right] at hz
  have hcj : cost i x j ≤ 3*ε := max_le
    (by linarith only [hu', hu, hj, he]) (by linarith only [hz, hε])
  change 1 / ((i : ℝ)+1) < ε at hi'
  have hcmin : cost i x (a i x) < 4*ε := by linarith only [hmin i x j, hi', hcj]
  obtain ⟨hclose, hnorm⟩ := max_lt_iff.mp hcmin
  refine ⟨?_, ?_⟩
  · change ‖z (a i x)‖ ≤ R + 1
    linarith only [hnorm, hε₁, hx']
  · rw [mul_comm, ← div_lt_iff₀ hr]
    exact hclose.trans_le hεδ

end KahlerRigidity.CheegerColding.BlowDown
