import CheegerColding.LimitExcess
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance to the image of a minimizing segment -/

noncomputable section
set_option autoImplicit false
open Metric Set Filter
open scoped Topology
namespace CheegerColding

variable {m : ℕ} {Y : Type*} [MetricSpace Y] [ProperSpace Y] {a b x : Y}

/-- The comparison works for a specified segment, a union of segments,
or any other nonempty subset of the zero set of the excess. -/
theorem HasExcessComparison.infDist_bound (H : HasExcessComparison m Y) (hm : 2 ≤ m)
    {S : Set Y} (hne : S.Nonempty) (hz : ∀ y ∈ S, excess a b y = 0)
    (hs : 0 < min (dist a x) (dist b x)) :
    excess a b x ≤ 8 * (infDist x S ^ (m+1) / min (dist a x) (dist b x)) ^ (m:ℝ)⁻¹ := by
  obtain ⟨y,hy,he⟩ := exists_mem_closure_infDist_eq_dist hne x
  have hc : closure S ⊆ {z | excess a b z = 0} :=
    closure_minimal hz (isClosed_eq (continuous_excess a b) continuous_const)
  rw [he]
  exact H.bound hm (excess_eq_zero_iff.mp (hc hy)) hs

/-- Parameter interval [0,1] with constant speed equal to the pole distance. -/
theorem HasExcessComparison.segment_bound (H : HasExcessComparison m Y) (hm : 2 ≤ m)
    {σ : ℝ → Y} (h₀ : σ 0 = a) (h₁ : σ 1 = b)
    (hσ : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (σ s) (σ t) = dist s t * dist a b)
    (hs : 0 < min (dist a x) (dist b x)) :
    excess a b x ≤ 8 * (infDist x (σ '' Icc (0:ℝ) 1) ^ (m+1) /
      min (dist a x) (dist b x)) ^ (m:ℝ)⁻¹ := by
  refine H.infDist_bound hm ((nonempty_Icc.mpr zero_le_one).image σ) ?_ hs
  rintro _ ⟨t,ht,rfl⟩
  have hL := hσ 0 ⟨le_rfl,zero_le_one⟩ t ht
  have hR := hσ 1 ⟨zero_le_one,le_rfl⟩ t ht
  rw [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at hL
  rw [h₁,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hR
  rw [excess,hL,hR]
  ring

omit [ProperSpace Y] in
/-- Excess is of smaller order than distance at every interior point
of a minimizing segment. This statement involves no choice of tangent. -/
theorem HasExcessComparison.first_order (H : HasExcessComparison m Y) (hm : 2 ≤ m)
    {y : Y} (hy : dist a y + dist y b = dist a b)
    (ha : a ≠ y) (hb : b ≠ y) :
    Tendsto (fun z => excess a b z / dist z y) (𝓝 y) (𝓝 0) := by
  have hs : 0 < min (dist a y) (dist b y) := lt_min (dist_pos.mpr ha) (dist_pos.mpr hb)
  have hlim : Tendsto (fun z => 8^m * dist z y / min (dist a z) (dist b z)) (𝓝 y) (𝓝 0) := by
    have hcont : ContinuousAt (fun z => 8^m * dist z y / min (dist a z) (dist b z)) y := by
      fun_prop (disch := exact hs.ne')
    simpa using hcont.tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmin : Continuous (fun z => min (dist a z) (dist b z)) := by fun_prop
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos hε m)),
    hmin.continuousAt.eventually (lt_mem_nhds hs)] with z hz hpos
  have he := excess_nonneg a b z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg he dist_nonneg)]
  rcases eq_or_ne z y with rfl|hne
  · simpa using hε
  have hd := dist_pos.mpr hne
  apply lt_of_pow_lt_pow_left₀ m hε.le
  refine lt_of_le_of_lt ?_ hz
  rw [div_pow,div_le_div_iff₀ (by positivity) hpos]
  have hh := H.power hm (x := z) hy
  rw [pow_succ] at hh
  linarith only [hh]

end CheegerColding
