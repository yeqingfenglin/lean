import CriticalMT.WeakVolume
import KEBall.CegrellSmoothApproximation

/-!
# A continuous E₀ test close at one point

A downward shift and a quadratic collar keep the target strictly below
the allowed excess. Pointwise approximation and finiteness of the
original Monge–Ampère measure make the exceptional sets small.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Filter MeasureTheory Metric Set KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open scoped ContDiff ENNReal Topology
namespace CriticalMT.Weak

theorem near_test {n : ℕ} (hn : 0 < n) {u : ComplexModel n → ℝ}
    (hu : IsE0 (complexUnitBall n) u) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ complexUnitBall n, c * ballQuadratic n x ≤ u x)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    {x : ComplexModel n} (hx : x ∈ complexUnitBall n) :
    ∃ v : ComplexModel n → ℝ, IsE0 (complexUnitBall n) v ∧ Continuous v ∧
      u x - ε < v x ∧ (topMeasure hu.locallyBoundedPsh
        {z ∈ complexUnitBall n | u z < v z - ε}).toReal ≤ δ := by
  let b (y : ComplexModel n) := c * ballQuadratic n y
  let w (y : ComplexModel n) := max (b y) (u y + -(ε/2))
  have hq := (ballQuadratic_isE0 n).const_mul hc
  obtain ⟨hw,K,hK,hKB,hEq⟩ := hq.max_shift (isCompact_closure_complexUnitBall n)
    hu.locallyBoundedPsh (hq.nonpositive_unitBall hn) (hu.nonpositive_unitBall hn) (half_pos he)
  have hlow (y) (_ : y ∈ complexUnitBall n) : c * ballQuadratic n y ≤ w y := le_max_left _ _
  obtain ⟨q,hmem,hs,_,_,hl,_⟩ :=
    exists_smoothApproximation_of_quadratic_collar hn hw hc hK hKB hEq.symm hlow
  have hx' : u x - ε < w x :=
    lt_of_lt_of_le (by linarith : u x - ε < u x + -(ε/2)) (le_max_right _ _)
  let S (j : ℕ) := {z ∈ complexUnitBall n | u z < q j z - ε}
  let μ := topMeasure hu.locallyBoundedPsh
  let _ : IsFiniteMeasure μ := ⟨hu.finiteMass⟩
  have hm (j) : MeasurableSet (S j) := by
    simpa [S,sub_eq_add_neg] using
      measurableSet_lt_of_locallyBoundedPsh hu.locallyBoundedPsh
        (locallyBoundedPsh_add_const (hmem j).locallyBoundedPsh (-ε))
  have hzero (z : ComplexModel n) : ∀ᶠ j in atTop, z ∉ S j := by
    by_cases hz : z ∈ complexUnitBall n
    · have hlt : w z < u z + ε := max_lt (lt_of_le_of_lt (hb z hz) (by linarith)) (by linarith)
      filter_upwards [(hl z hz).eventually (gt_mem_nhds hlt)] with j hj
      exact fun h => (not_lt_of_ge (by linarith : q j z - ε ≤ u z)) h.2
    exact Eventually.of_forall fun _ h => hz h.1
  have hmass : Tendsto (fun j => (μ (S j)).toReal) atTop (𝓝 0) := by
    let F (j : ℕ) := (S j).indicator (fun _ => (1:ℝ))
    have ht : Tendsto (fun j => ∫ z, F j z ∂μ) atTop
        (𝓝 (∫ _ : ComplexModel n, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _
        (integrable_const _)
      · apply Eventually.of_forall
        intro z
        apply tendsto_const_nhds.congr'
        filter_upwards [hzero z] with j hj
        exact (indicator_of_notMem hj _).symm
      · exact Eventually.of_forall fun j => aestronglyMeasurable_const.indicator (hm j)
      exact Eventually.of_forall fun j => Eventually.of_forall fun z => by
        by_cases h : z ∈ S j <;> simp [F,h]
    simpa [F, integral_indicator (hm _),setIntegral_const,measureReal_def] using ht
  obtain ⟨j,hj,hj'⟩ := ((hl x hx).eventually (lt_mem_nhds hx') |>.and
    (hmass.eventually (gt_mem_nhds hd))).exists
  exact ⟨q j,hmem j,(hs j).continuous,hj,hj'.le⟩

end CriticalMT.Weak
