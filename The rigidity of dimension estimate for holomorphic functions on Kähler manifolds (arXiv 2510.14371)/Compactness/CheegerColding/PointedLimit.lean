import CheegerColding.Busemann
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Choose

/-!
# Pointed metric limits

The approximation maps go from the limit into each space. They need
neither continuity nor a global distortion bound. All metric control is
eventual on every fixed ball about the basepoint.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

open Filter Metric Set
open scoped Topology

/-- Pointed Gromov–Hausdorff approximation data, with exact basepoints. -/
structure PointedLimit {Y : Type*} [MetricSpace Y] (o : Y)
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] (p : ∀ i, X i) where
  sample : ∀ i, Y → X i
  base : ∀ i, sample i o = p i
  distortion : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      |dist (sample i x) (sample i y) - dist x y| ≤ ε
  dense : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ z ∈ closedBall (p i) R, ∃ x ∈ closedBall o (R+ε), dist (sample i x) z ≤ ε

namespace PointedLimit

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p)

theorem dist_tendsto (x y : Y) :
    Tendsto (fun i => dist (L.sample i x) (L.sample i y)) atTop (𝓝 (dist x y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := dist x o + dist y o + 1
  have hx := dist_nonneg (x := x) (y := o)
  have hy := dist_nonneg (x := y) (y := o)
  have hR : 0 < R := by unfold R; linarith
  filter_upwards [L.distortion R hR (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi x (mem_closedBall.mpr (by unfold R; linarith))
    y (mem_closedBall.mpr (by unfold R; linarith))).trans_lt (half_lt_self hε)

include L

/-- Pull back an entire segment using density, with its exact endpoints.
There is a single bounding ball for all sufficiently small errors. -/
private theorem approx_segment (hs : ∀ i, HasSegments (X i)) (x y : Y)
    (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ v : ℝ → Y, v 0 = x ∧ v 1 = y ∧
      (∀ t, v t ∈ closedBall o (dist x o + dist x y + 4)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |dist (v s) (v t) - dist s t * dist x y| ≤ 4*ε := by
  let R := dist x o + dist x y + 3
  have hx := dist_nonneg (x := x) (y := o)
  have hxy := dist_nonneg (x := x) (y := y)
  have hR : 0 < R := by unfold R; linarith
  have hR' : 0 < R+1 := by linarith
  have hxR : x ∈ closedBall o (R+1) := mem_closedBall.mpr (by unfold R; linarith)
  have hyR : y ∈ closedBall o (R+1) :=
    mem_closedBall.mpr (by unfold R; linarith [dist_triangle y x o, dist_comm y x])
  obtain ⟨i, hd, hn⟩ := ((L.distortion (R+1) hR' ε hε.1).and (L.dense R hR ε hε.1)).exists
  obtain ⟨σ, h0, h1, hσ⟩ := hs i (L.sample i x) (L.sample i y)
  have hlen := hd x hxR y hyR
  have hxo := hd x hxR o (mem_closedBall_self hR'.le)
  rw [L.base] at hxo
  have hnear (t : ℝ) : ∃ z ∈ closedBall o (R+1),
      (t = 0 → z = x) ∧ (t = 1 → z = y) ∧
      (t ∈ Icc (0 : ℝ) 1 → dist (L.sample i z) (σ t) ≤ ε) := by
    by_cases ht0 : t = 0
    · subst t
      exact ⟨x, hxR, fun _ => rfl, fun h => (zero_ne_one h).elim,
        fun _ => by rw [h0, dist_self]; exact hε.1.le⟩
    by_cases ht1 : t = 1
    · subst t
      exact ⟨y, hyR, fun h => (ht0 h).elim, fun _ => rfl,
        fun _ => by rw [h1, dist_self]; exact hε.1.le⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hleft := hσ t ht 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hleft
      have htR : σ t ∈ closedBall (p i) R := by
        rw [mem_closedBall]
        apply (dist_triangle (σ t) (L.sample i x) (p i)).trans
        rw [hleft]
        unfold R
        have hub := mul_le_of_le_one_left
          (dist_nonneg (x := L.sample i x) (y := L.sample i y)) ht.2
        linarith only [hub, (abs_le.mp hlen).2, (abs_le.mp hxo).2, hε.2]
      obtain ⟨z, hz, hz'⟩ := hn (σ t) htR
      exact ⟨z, closedBall_subset_closedBall (by linarith [hε.2] : R+ε ≤ R+1) hz,
        fun h => (ht0 h).elim, fun h => (ht1 h).elim, fun _ => hz'⟩
    · exact ⟨x, hxR, fun _ => rfl, fun h => (ht1 h).elim, fun h => (ht h).elim⟩
  choose v hv hv0 hv1 hvd using hnear
  refine ⟨v, hv0 0 rfl, hv1 1 rfl, ?_, ?_⟩
  · intro t
    exact closedBall_subset_closedBall (by unfold R; linarith) (hv t)
  intro s hs t ht
  have hst : dist s t ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2]
  have hscale : |dist (σ s) (σ t) - dist s t * dist x y| ≤ ε := by
    rw [hσ s hs t ht, ← mul_sub, abs_mul, abs_of_nonneg dist_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hst).trans hlen
  have hA := dist_triangle4 (L.sample i (v s)) (σ s) (σ t) (L.sample i (v t))
  have hB := dist_triangle4 (σ s) (L.sample i (v s)) (L.sample i (v t)) (σ t)
  rw [dist_comm (σ t)] at hA
  rw [dist_comm (σ s) (L.sample i (v s))] at hB
  rw [abs_le]
  constructor <;> linarith only [hA, hB, hvd t ht, hvd s hs, abs_le.mp hscale,
    abs_le.mp (hd _ (hv s) _ (hv t))]

/-- A proper pointed limit of geodesic spaces is geodesic. A single
cluster point in the product of compact balls retains all pairwise
distance identities at once. -/
theorem hasSegments [ProperSpace Y] (hs : ∀ i, HasSegments (X i)) : HasSegments Y := by
  intro x y
  let : Nonempty Y := ⟨o⟩
  choose! v h0 h1 hb hd using L.approx_segment hs x y
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hK := isCompact_univ_pi (fun _ : ℝ => isCompact_closedBall o (dist x o + dist x y + 4))
  obtain ⟨c, _, hc⟩ := hK.exists_mapClusterPt (f := 𝓝[>] (0 : ℝ)) (u := v) (by
    apply le_principal_iff.mpr
    change ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ (univ : Set ℝ),
      v ε t ∈ closedBall o (dist x o + dist x y + 4)
    exact hε.mono fun ε h t _ => hb ε h t)
  obtain ⟨U, hU, htend⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hv := tendsto_pi_nhds.mp htend
  have hu := hε.filter_mono hU
  refine ⟨c, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (hv 0)
      (tendsto_const_nhds.congr' (hu.mono fun ε h => (h0 ε h).symm))
  · exact tendsto_nhds_unique (hv 1)
      (tendsto_const_nhds.congr' (hu.mono fun ε h => (h1 ε h).symm))
  intro s hs t ht
  have hlim : Tendsto (fun ε : ℝ => 4*ε) (U : Filter ℝ) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε) (U : Filter ℝ) (𝓝 0) :=
      tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)
    simpa only [mul_zero] using h.const_mul 4
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto
    (((hv s).dist (hv t)).sub_const (dist s t * dist x y)).abs hlim
    (hu.mono fun ε h => hd ε h s hs t ht)

end PointedLimit

end CheegerColding
