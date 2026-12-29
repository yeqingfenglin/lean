import CheegerColding.LinePoles
import CheegerColding.LimitTranslations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Measurable return maps for pointed convergence

The sampling maps have no assumed regularity. A measurable first
choice from a countable set of candidate centers recovers all distances
to samples on expanding balls, with error tending uniformly to zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.PointedLimit

open TopologicalSpace

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i} (L : PointedLimit o X p)

/-- Distances from a point in the source to all sampled points in a
fixed ball can be read back on the limit, with uniform vanishing error. -/
structure BorelInverse (L : PointedLimit o X p) where
  radius : ℕ → ℝ
  positive : ∀ i, 0 < radius i
  grows : Tendsto radius atTop atTop
  pull : ∀ i, X i → Y
  measurable : ∀ i, Measurable (pull i)
  tracks : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ x ∈ closedBall (p i) (radius i), ∀ y ∈ closedBall o R,
      |dist (pull i x) y - dist x (L.sample i y)| ≤ ε

private theorem measurable_inverse_on_ball [ProperSpace Y] (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ f : X i → Y, Measurable f ∧
      ∀ x ∈ closedBall (p i) R, ∀ y ∈ closedBall o R,
        |dist (f x) y - dist x (L.sample i y)| ≤ ε := by
  classical
  let _ : Nonempty Y := ⟨o⟩
  let a := denseSeq Y
  let t := ε/4
  have ht : 0 < t := by unfold t; positivity
  let S := R+2*t
  have hS : 0 < S := by unfold S; positivity
  filter_upwards [L.dense R hR t ht,L.distortion S hS t ht] with i hi hd
  let P (x : X i) (n : ℕ) : Prop :=
    x ∉ closedBall (p i) R ∨ (a n ∈ closedBall o S ∧ dist x (L.sample i (a n)) ≤ 3*t)
  have hp (x : X i) : ∃ n, P x n := by
    by_cases hx : x ∈ closedBall (p i) R
    · obtain ⟨z,hz,hzx⟩ := hi x hx
      obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) z t ht
      have hzS : z ∈ closedBall o S :=
        closedBall_subset_closedBall (show R+t ≤ S by unfold S; linarith) hz
      have hnS : a n ∈ closedBall o S := by
        change dist z (a n) < t at hn
        apply mem_closedBall.mpr
        unfold S
        linarith only [mem_closedBall.mp hz,dist_triangle (a n) z o,hn,dist_comm (a n) z]
      refine ⟨n,Or.inr ⟨hnS,?_⟩⟩
      change dist z (a n) < t at hn
      linarith only [dist_triangle x (L.sample i z) (L.sample i (a n)),hzx,
        dist_comm x (L.sample i z),hn,(abs_le.mp (hd z hzS (a n) hnS)).2]
    · exact ⟨0,Or.inl hx⟩
  have hm (n : ℕ) : MeasurableSet {x | P x n} := by
    have hn : MeasurableSet {_x : X i | a n ∈ closedBall o S} :=
      (measurable_const (a := a n)) measurableSet_closedBall
    exact measurableSet_closedBall.compl.union (hn.inter measurableSet_closedBall)
  refine ⟨(fun x => a (Nat.find (hp x))), (measurable_of_countable a).comp
    (measurable_find hp hm),?_⟩
  intro x hx y hy
  obtain ⟨hn,hx'⟩ := (Nat.find_spec (hp x)).resolve_left (not_not.mpr hx)
  have hyS := closedBall_subset_closedBall (show R ≤ S by unfold S; linarith) hy
  have h₁ := hd _ hn _ hyS
  have h₂ := abs_dist_sub_le x (L.sample i (a (Nat.find (hp x)))) (L.sample i y)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,hx',show ε = 4*t by unfold t; ring]

theorem exists_borelInverse [ProperSpace Y] : Nonempty (BorelInverse L) := by
  classical
  let S (j : ℕ) := (j : ℝ)+1
  let e (j : ℕ) := 1 / S j
  have hs (j : ℕ) : 0 < S j := by unfold S; positivity
  let P (i j : ℕ) (f : X i → Y) := ∀ x ∈ closedBall (p i) (S j), ∀ y ∈ closedBall o (S j),
    |dist (f x) y - dist x (L.sample i y)| ≤ e j
  obtain ⟨n,hn,hgood⟩ := diagonal_choice (fun i j => ∃ f : X i → Y, Measurable f ∧ P i j f)
    (fun j => L.measurable_inverse_on_ball (S j) (e j) (hs j) (one_div_pos.mpr (hs j)))
  have hex (i : ℕ) : ∃ f : X i → Y, Measurable f ∧
      ((∃ g : X i → Y, Measurable g ∧ P i (n i) g) → P i (n i) f) := by
    by_cases hi : ∃ g : X i → Y, Measurable g ∧ P i (n i) g
    · obtain ⟨g,hg,hg'⟩ := hi
      exact ⟨g,hg,fun _ => hg'⟩
    · exact ⟨fun _ => o,measurable_const,fun h => (hi h).elim⟩
  choose f hf hp using hex
  have hg : Tendsto (S ∘ n) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (n i : ℝ)).le) (tendsto_natCast_atTop_atTop.comp hn)
  have he : Tendsto (e ∘ n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  refine ⟨S ∘ n,fun i => hs (n i),hg,f,hf,?_⟩
  intro R _ ε hε
  filter_upwards [hgood,hg.eventually (eventually_ge_atTop R),
    he.eventually (gt_mem_nhds hε)] with i hi hiR hie
  exact fun x hx y hy => (hp i hi x hx y (closedBall_subset_closedBall hiR hy)).trans hie.le

end CheegerColding.PointedLimit
