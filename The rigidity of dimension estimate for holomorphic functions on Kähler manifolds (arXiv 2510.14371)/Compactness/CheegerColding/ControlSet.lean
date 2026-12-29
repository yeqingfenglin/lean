import CheegerColding.DistanceDistortion
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Compact distance coordinate pieces with a uniform neighborhood size
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {D r : ℝ}
  {f : Y → Z} {x : Y} {j : ℕ}

def controlSet (D r : ℝ) (f : Y → Z) : Set Y :=
  {x | ∀ y, dist x y < r → dist (f x) (f y) ≤ D * dist x y ∧ dist x y ≤ D * dist (f x) (f y)}

theorem isClosed_controlSet (hf : Continuous f) : IsClosed (controlSet D r f) := by
  let A (y : Y) := {x | r ≤ dist x y} ∪
    ({x | dist (f x) (f y) ≤ D * dist x y} ∩ {x | dist x y ≤ D * dist (f x) (f y)})
  have he : controlSet D r f = ⋂ y, A y := by
    ext x
    simp only [controlSet,mem_ofPred_eq,mem_iInter,A,mem_union,mem_inter_iff]
    exact forall_congr' fun y => by rw [imp_iff_not_or,not_lt]
  rw [he]
  exact isClosed_iInter fun _ => (isClosed_le continuous_const (by fun_prop)).union
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem compact_control_piece [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [μ.Regular] {A S : Set Y} (hA : MeasurableSet A) (hs : S ⊆ A)
    (hp : μ S ≠ 0) (hf : Continuous f) (hc : ∀ x ∈ S, ControlsDistances D f x) :
    ∃ B ⊆ A, IsCompact B ∧ 0 < μ B ∧ BiLipOn D B f ∧ ∃ r : ℝ, 0 < r ∧ B ⊆ controlSet D r f := by
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero hp
  let _ : Nonempty Y := ⟨x₀⟩
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B (n i : ℕ) := controlSet D (r n) f ∩ closedBall (denseSeq Y i) (r n/3)
  have hsub : S ⊆ ⋃ n, ⋃ i, A ∩ B n i := by
    intro x hx
    obtain ⟨s,hsp,h⟩ := hc x hx
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hsp)).exists
    obtain ⟨i,hi⟩ := denseRange_iff.mp (denseRange_denseSeq Y) x (r n/3) (by have := hr n; positivity)
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,hs hx,fun y hy => h y (hy.trans hn),
      mem_closedBall.mpr hi.le⟩⟩
  obtain ⟨n,i,hi⟩ : ∃ n i, μ (A ∩ B n i) ≠ 0 := by
    by_contra! hn
    exact hp (measure_mono_null hsub (measure_iUnion_null fun n => measure_iUnion_null (hn n)))
  have hB : IsCompact (B n i) := (isCompact_closedBall _ _).inter_left (isClosed_controlSet hf)
  have hm := hA.inter hB.measurableSet
  obtain ⟨T,hT,hcT,htT⟩ := hm.exists_lt_isCompact_of_ne_top
    (measure_ne_top_of_subset inter_subset_right hB.measure_lt_top.ne) (pos_of_ne_zero hi)
  have hT' : T ⊆ controlSet D (r n) f := fun _ hx => (hT hx).2.1
  refine ⟨T,hT.trans inter_subset_left,hcT,htT,?_,r n,hr n,hT'⟩
  intro x hx y hy
  apply hT' hx y
  linarith only [mem_closedBall.mp (hT hx).2.2,mem_closedBall.mp (hT hy).2.2,hr n,
    dist_triangle_right x y (denseSeq Y i)]

end CheegerColding
