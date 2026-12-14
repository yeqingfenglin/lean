import CheegerColding.MetricExtractionModel
import CheegerColding.LinePoles

/-!
# Passing from finite distance matrices to sampling maps

Both nets use the same finite set of labels, with the center marked.
A nearest-label choice is made only on the working ball. The final
diagonal argument keeps the same approximation maps at all fixed scales.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding.MetricExtraction

open Filter Metric Set
open scoped Topology

variable {Y : Type*} [MetricSpace Y]

/-- An approximation with a radial bound relative to the point being
lifted. This bound permits restricting the working radius. -/
def Approx {Z : Type*} [MetricSpace Z] (o : Y) (p : Z) (f : Y → Z) (R ε : ℝ) : Prop :=
  (∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R, |dist (f x) (f y) - dist x y| ≤ ε) ∧
    ∀ z ∈ closedBall p R, ∃ x, dist x o ≤ dist z p + ε ∧ dist (f x) z ≤ ε

/-- Matching finite nets give approximate maps which preserve basepoints
exactly, even when multiple labels represent the same limit point. -/
theorem net_approx {Z : Type*} [MetricSpace Z] {J : Type} (u : J → Z) (v : J → Y)
    (o : J) {R δ : ℝ} (hδ : 0 < δ)
    (hmat : ∀ a b, |dist (u a) (u b) - dist (v a) (v b)| ≤ δ)
    (hsrc : ∀ x, dist x (u o) ≤ R → ∃ a, dist x (u a) ≤ δ)
    (htgt : ∀ z, dist z (v o) ≤ R+2*δ → ∃ a, dist z (v a) ≤ 2*δ) :
    ∃ f : Y → Z, f (v o) = u o ∧ Approx (v o) (u o) f R (5*δ) := by
  have hex (z : Y) : ∃ a, (z = v o → a = o) ∧
      (dist z (v o) ≤ R+2*δ → dist z (v a) ≤ 2*δ) := by
    by_cases he : z = v o
    · exact ⟨o, fun _ => rfl, fun _ => by rw [he, dist_self]; positivity⟩
    by_cases hz : dist z (v o) ≤ R+2*δ
    · obtain ⟨a, ha⟩ := htgt z hz
      exact ⟨a, fun h => (he h).elim, fun _ => ha⟩
    exact ⟨o, fun _ => rfl, fun h => (hz h).elim⟩
  choose a ha hb using hex
  refine ⟨u ∘ a, congrArg u (ha _ rfl), ?_, ?_⟩
  · intro z hz w hw
    have hz' := hb z (by linarith only [hδ, mem_closedBall.mp hz])
    have hw' := hb w (by linarith only [hδ, mem_closedBall.mp hw])
    have hu := abs_le.mp (hmat (a z) (a w))
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith only [hz', hw', hu, dist_triangle4_left z w (v (a z)) (v (a w)),
      dist_triangle4_right z w (v (a z)) (v (a w))]
  · intro x hx
    obtain ⟨b, hxb⟩ := hsrc x (mem_closedBall.mp hx)
    have hrad : dist (v b) (v o) ≤ dist x (u o) + 2*δ := by
      have hu := dist_triangle (u b) x (u o)
      rw [dist_comm (u b) x] at hu
      linarith only [hu, hxb, (abs_le.mp (hmat b o)).1]
    refine ⟨v b, by linarith only [hrad, hδ], ?_⟩
    have hnear := hb (v b) (by linarith only [hrad, mem_closedBall.mp hx])
    rw [dist_comm]
    simp only [Function.comp_apply]
    linarith only [dist_triangle x (u b) (u (a (v b))), hnear, hxb, (abs_le.mp
      (hmat b (a (v b)))).2, hδ]

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]

/-- For any fixed radius and tolerance, all sufficiently late spaces
are approximated by the completed limit. -/
theorem eventually_approx {ι : Type} (u : ∀ i, ι → X i) (v : ι → Y) (o : ι)
    (hv : DenseRange v)
    (hlim : ∀ a b, Tendsto (fun i => dist (u i a) (u i b)) atTop (𝓝 (dist (v a) (v b))))
    (hnets : ∀ R δ : ℝ, 0 < δ → ∃ (N : ℕ) (e : Fin N → ι),
      ∀ i x, dist x (u i o) ≤ R → ∃ a, dist x (u i (e a)) ≤ δ)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ f : Y → X i, f (v o) = u i o ∧ Approx (v o) (u i o) f R ε := by
  let δ := min 1 (ε/5)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδε : 5*δ ≤ ε := by linarith only [show δ ≤ ε/5 from min_le_right ..]
  obtain ⟨N, e, hnet⟩ := hnets (R+2*δ+1) δ hδ
  have hcover := net_in_limit hv hlim hδ (show δ ≤ 1 from min_le_left ..) e hnet
  let l : Option (Fin N) → ι := fun a => a.elim o e
  have hmat : ∀ᶠ i in atTop, ∀ a b,
      |dist (u i (l a)) (u i (l b)) - dist (v (l a)) (v (l b))| ≤ δ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hlim (l a) (l b)) δ hδ] with i hi
    rw [Real.dist_eq] at hi
    exact hi.le
  filter_upwards [hmat] with i hi
  have hsrc (x : X i) (hx : dist x (u i (l none)) ≤ R) :
      ∃ a, dist x (u i (l a)) ≤ δ := by
    obtain ⟨a, ha⟩ := hnet i x (hx.trans (by linarith only [hδ]))
    exact ⟨some a, ha⟩
  have htgt (z : Y) (hz : dist z (v (l none)) ≤ R+2*δ) :
      ∃ a, dist z (v (l a)) ≤ 2*δ := by
    obtain ⟨a, ha⟩ := hcover z hz
    exact ⟨some a, ha⟩
  obtain ⟨f, hf, ha, hb⟩ := net_approx (u i ∘ l) (v ∘ l) none hδ hi hsrc htgt
  refine ⟨f, hf, fun x hx y hy => (ha x hx y hy).trans hδε, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxz⟩ := hb z hz
  exact ⟨x, hx.trans (add_le_add_right hδε _), hxz.trans hδε⟩

/-- Diagonalize the eventual approximation statements to select a
single pointed sampling sequence. -/
theorem pointed_limit {o : Y} {p : ∀ i, X i}
    (h : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ f : Y → X i, f o = p i ∧ Approx o (p i) f R ε) :
    Nonempty (PointedLimit o X p) := by
  obtain ⟨n, hn, he⟩ := diagonal_choice (fun i j =>
    ∃ f : Y → X i, f o = p i ∧ Approx o (p i) f ((j : ℝ)+1) (1/((j : ℝ)+1)))
    (fun j => h _ _ (by positivity))
  let R i := (n i : ℝ) + 1
  let δ i := 1 / R i
  let P (i : ℕ) := ∃ f : Y → X i, f o = p i ∧ Approx o (p i) f (R i) (δ i)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (n i : ℝ)).le)
      (tendsto_natCast_atTop_atTop.comp hn)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have hchoose (i : ℕ) : ∃ f : Y → X i, f o = p i ∧ (P i → Approx o (p i) f (R i) (δ i)) := by
    by_cases hi : P i
    · obtain ⟨f, hf, ha⟩ := hi
      exact ⟨f, hf, fun _ => ha⟩
    · exact ⟨fun _ => p i, rfl, fun h => (hi h).elim⟩
  choose f hf ha using hchoose
  refine ⟨⟨f, hf, ?_, ?_⟩⟩
  · intro S _ ε hε
    filter_upwards [he, hR.eventually (eventually_ge_atTop S),
      hδ.eventually (eventually_lt_nhds hε)] with i hi hSi hεi
    intro x hx y hy
    exact ((ha i hi).1 x (closedBall_subset_closedBall hSi hx)
      y (closedBall_subset_closedBall hSi hy)).trans hεi.le
  · intro S _ ε hε
    filter_upwards [he, hR.eventually (eventually_ge_atTop S),
      hδ.eventually (eventually_lt_nhds hε)] with i hi hSi hεi
    intro z hz
    obtain ⟨y, hy, hd⟩ := (ha i hi).2 z (closedBall_subset_closedBall hSi hz)
    exact ⟨y, mem_closedBall.mpr (hy.trans (add_le_add (mem_closedBall.mp hz) hεi.le)),
      hd.trans hεi.le⟩

end CheegerColding.MetricExtraction
