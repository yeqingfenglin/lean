import KahlerRigidity.Second
import Mathlib.Tactic.FieldSimp

/-!
# Collapse of large balls

The only volume comparison used here is radial Bishop–Gromov monotonicity
at a single base point. If maximal growth fails, the volume ratios tend
to zero uniformly over centers in any fixed multiple of the radius. The
multiple may depend on a chosen scale in a tangent cone.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {n : ℕ} {p x : X}

/-- Unnormalized Euclidean volume ratio in real dimension twice the complex dimension. -/
def volumeRatio (μ : Measure X) (n : ℕ) (p : X) (r : ℝ) : ℝ :=
  (μ (ball p r)).toReal / r^(2*n)

/-- The radial Bishop–Gromov inequality for nonnegative Ricci curvature. -/
def BishopGromov (μ : Measure X) (n : ℕ) (p : X) : Prop :=
  AntitoneOn (volumeRatio μ n p) (Set.Ioi 0)

theorem volumeRatio_nonneg (μ : Measure X) (n : ℕ) (p : X) {r : ℝ} (hr : 0 < r) :
    0 ≤ volumeRatio μ n p r :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le _)

/-- A single small volume ratio controls every larger scale. -/
theorem volumeRatio_tendsto_zero (bg : BishopGromov μ n p)
    (h : ¬MaximalVolumeGrowth μ n) : Tendsto (volumeRatio μ n p) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∃ r : ℝ, 0 < r ∧ volumeRatio μ n p r < ε := by
    by_contra! hlarge
    exact h ⟨p, ε, hε, fun r hr => (le_div_iff₀ (pow_pos hr _)).mp (hlarge r hr)⟩
  obtain ⟨r, hr, hsmall⟩ := hsmall
  filter_upwards [eventually_ge_atTop r] with R hR
  have hpos := hr.trans_le hR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (volumeRatio_nonneg μ n p hpos)]
  exact (bg hr hpos hR).trans_lt hsmall

/-- Explicit cost of moving the center. Finiteness is only needed for the larger ball. -/
theorem volumeRatio_le_of_center_shift {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hf : μ (ball p (b*r)) ≠ ⊤) (hx : r + dist x p ≤ b*r) :
    volumeRatio μ n x r ≤ b^(2*n) * volumeRatio μ n p (b*r) := by
  unfold volumeRatio
  refine (div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hf (measure_mono (ball_subset_ball' hx))) (pow_nonneg hr.le _)).trans_eq ?_
  rw [mul_pow]
  field_simp

/-- A uniform estimate at every sufficiently large radius. The order of
quantifiers is essential: the displacement factor is fixed before the radius. -/
theorem eventually_volumeRatio_lt_moving (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ x : X, dist p x ≤ C*r → volumeRatio μ n x r < ε := by
  let b := 1 + |C|
  have hb : 0 < b := by unfold b; positivity
  have ht : Tendsto (fun r : ℝ => b*r) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  have hlim : Tendsto (fun r : ℝ => b^(2*n) * volumeRatio μ n p (b*r)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((volumeRatio_tendsto_zero bg h).comp ht).const_mul (b^(2*n))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hε)] with r hr hsmall
  intro x hx
  refine (volumeRatio_le_of_center_shift hr hb (hf _ (mul_pos hb hr)) ?_).trans_lt hsmall
  rw [dist_comm, show b = 1 + |C| from rfl, add_mul, one_mul]
  exact add_le_add le_rfl (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hr.le))

/-- In particular a fixed positive fraction of a blow-down radius still
has vanishing volume ratio, uniformly on bounded sets in the blow-down. -/
theorem volumeRatio_tendsto_zero_moving {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    {q : ι → X} {a C : ℝ} (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (hR : Tendsto R l atTop) (ha : 0 < a) (hq : ∀ᶠ i in l, dist p (q i) ≤ C * R i) :
    Tendsto (fun i => volumeRatio μ n (q i) (a * R i)) l (𝓝 0) := by
  have ht := hR.const_mul_atTop ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (eventually_volumeRatio_lt_moving bg hf h (C/a) ε hε),
    ht.eventually (eventually_gt_atTop 0), hq] with i hi hr hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (volumeRatio_nonneg μ n (q i) hr)]
  apply hi
  rwa [← mul_assoc, div_mul_cancel₀ _ ha.ne']

end KahlerRigidity.CheegerColding
