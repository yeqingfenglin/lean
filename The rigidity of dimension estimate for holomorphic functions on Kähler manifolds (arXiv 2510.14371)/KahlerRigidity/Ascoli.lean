import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # A sequential compactness lemma for discontinuous comparison maps

The approximating functions need only be equicontinuous eventually, at
each point and tolerance. Individual functions may be discontinuous.
-/

noncomputable section
namespace KahlerRigidity

open Filter TopologicalSpace
open scoped Topology

variable {D : Type*} [MetricSpace D] {s : Set D}

private theorem bound_initial_terms (f : ℕ → ℂ) {C : ℝ}
    (h : ∀ᶠ i in atTop, ‖f i‖ ≤ C) : ∃ M : ℝ, ∀ i, ‖f i‖ ≤ M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨B,hB⟩ := ((Set.finite_Iio N).image (fun i => ‖f i‖)).bddAbove
  refine ⟨max B C, fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact le_max_of_le_left (hB (Set.mem_image_of_mem _ hi))
  · exact le_max_of_le_right (hN i hi)

/-- A diagonal subsequence converges on the dense sequence. The eventual
modulus of continuity upgrades this to locally uniform convergence. -/
theorem compactness_of_asymptotic_control [SecondCountableTopology D]
    (hs : s.Nonempty) (f : ℕ → D → ℂ)
    (hb : ∀ x ∈ s, ∃ M : ℝ, ∀ᶠ i in atTop, ‖f i x‖ ≤ M)
    (he : ∀ x ∈ s, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in atTop, ∀ y ∈ s,
      dist x y < δ → dist (f i x) (f i y) < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : D → ℂ, TendstoLocallyUniformlyOn (f ∘ φ) g atTop s := by
  classical
  let : Nonempty s := hs.to_subtype
  let a := denseSeq s
  have hbound (j : ℕ) : ∃ M : ℝ, ∀ i, ‖f i (a j)‖ ≤ M := by
    obtain ⟨M,hM⟩ := hb (a j) (a j).property
    exact bound_initial_terms _ hM
  choose M hM using hbound
  let b : ℕ → ℕ → ℂ := fun i j => f i (a j)
  have hcomp := isCompact_univ_pi (fun j : ℕ => isCompact_closedBall (0 : ℂ) (M j))
  obtain ⟨c,_,φ,hφ,hc⟩ := hcomp.tendsto_subseq (x := b) (by
    intro i j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM j i)
  have ht (j : ℕ) : Tendsto (fun i => f (φ i) (a j)) atTop (𝓝 (c j)) :=
    tendsto_pi_nhds.mp hc j
  have hpt (x : D) (hx : x ∈ s) : ∃ z, Tendsto (fun i => f (φ i) x) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := he x hx (ε/4) (by positivity)
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq s) ⟨x,hx⟩ δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hδ')
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp (ht j).cauchySeq (ε/4) (by positivity)
    refine ⟨max N K,fun i hi l hl => ?_⟩
    obtain ⟨hi₁,hi₂⟩ := max_le_iff.mp hi
    obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
    have hi' := hN i hi₁ (a j) (a j).property hj
    have hl' := hN l hl₁ (a j) (a j).property hj
    rw [dist_comm] at hl'
    exact (dist_triangle (f (φ i) x) (f (φ i) (a j)) (f (φ l) x)).trans_lt
      (by linarith [dist_triangle (f (φ i) (a j)) (f (φ l) (a j)) (f (φ l) x),
        hK i hi₂ l hl₂])
  have hpt' (x : D) : ∃ z, x ∈ s → Tendsto (fun i => f (φ i) x) atTop (𝓝 z) := by
    by_cases hx : x ∈ s
    · obtain ⟨z,hz⟩ := hpt x hx
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using hpt'
  refine ⟨φ,hφ,g,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨δ,hδ,hδ'⟩ := he x hx (ε/4) (by positivity)
  have hh := hφ.tendsto_atTop.eventually hδ'
  refine ⟨s ∩ Metric.ball x δ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hδ), ?_⟩
  filter_upwards [hh,Metric.tendsto_nhds.mp (hg x hx) (ε/4) (by positivity)] with i hi hi'
  rintro y ⟨hy',hy⟩
  have hyx : dist x y < δ := (dist_comm x y).trans_lt hy
  have hlim : dist (g x) (g y) ≤ ε/4 :=
    le_of_tendsto ((hg x hx).dist (hg y hy'))
      (hh.mono (fun j hj => (hj y hy' hyx).le))
  rw [dist_comm] at hlim hi'
  change dist (g y) (f (φ i) y) < ε
  linarith [dist_triangle (g y) (g x) (f (φ i) y),
    dist_triangle (g x) (f (φ i) x) (f (φ i) y),hi y hy' hyx]

end KahlerRigidity
