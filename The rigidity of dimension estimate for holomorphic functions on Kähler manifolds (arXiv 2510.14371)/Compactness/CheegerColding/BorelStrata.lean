import CheegerColding.MaximalTangent

/-!
# The metric strata are countable unions of closed sets

The margin in a sufficiently accurate flat test absorbs a change of
the marked point. No measurability hypothesis on flat tests is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {x o : Y} {j k m : ℕ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i} {κ : ℕ → ℝ} {K : ℝ}

theorem closure_flatBad_subset_stratum (j k : ℕ) :
    closure (flatBad (k+1) j Y) ⊆ stratum k Y := by
  intro x hx T _ _ v A h
  obtain ⟨f,hf,h₀⟩ := h.hasFlat v
  let R := (j:ℝ)+1
  let ε := 1/R
  have hR : 0 < R := by unfold R; positivity
  have he : 0 < ε := one_div_pos.mpr hR
  obtain ⟨i,hi,hi'⟩ := ((A.vanishes.eventually (gt_mem_nhds he)).and
    (A.limit.distortion R hR (ε*1/3) (by positivity))).exists
  have hp : 0 < (A.scale i).val := (A.scale i).property
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hx (ε*1/3*(A.scale i).val) (by positivity)
  apply hy ⟨1*(A.scale i).val,mul_pos zero_lt_one hp⟩ (by
    change 1*(A.scale i).val ≤ ε
    simpa using hi.le)
  refine approximate_flat_after_scale zero_lt_one he (A.limit.sample i ∘ f) ?_ ?_
  · rw [Function.comp_apply,h₀,A.limit.base,Rescaling.dist_eq]
    apply (div_le_iff₀ hp).mpr
    exact (dist_comm y x).le.trans hy'.le
  · have hs (a) (ha : a ∈ closedBall 0 R) : f a ∈ closedBall v R :=
      mem_closedBall.mpr (by rw [← h₀,hf.dist_eq]; exact mem_closedBall.mp ha)
    intro a ha b hb
    simpa only [Function.comp_apply,hf.dist_eq,mul_one] using hi' _ (hs a ha) _ (hs b hb)

theorem PointedLimit.stratum_eq (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (κ i) (X i)) (hk : ∀ i, κ i ≤ K) (k : ℕ) :
    stratum k Y = ⋃ j, closure (flatBad (k+1) j Y) :=
  subset_antisymm ((L.stratum_cover hm M hk k).trans (iUnion_mono fun _ => subset_closure))
    (iUnion_subset fun j => closure_flatBad_subset_stratum j k)

theorem PointedLimit.measurable_stratum [MeasurableSpace Y] [BorelSpace Y]
    (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (κ i) (X i)) (hk : ∀ i, κ i ≤ K) (k : ℕ) :
    MeasurableSet (stratum k Y) := by
  rw [L.stratum_eq hm M hk k]
  exact MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet

end CheegerColding
