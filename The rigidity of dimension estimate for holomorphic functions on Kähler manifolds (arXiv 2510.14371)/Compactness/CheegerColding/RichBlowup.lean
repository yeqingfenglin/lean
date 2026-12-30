import CheegerColding.RichBlowupSelection
import CheegerColding.Rescaling

/-!
# Blow-ups that retain a Hausdorff dimension lower bound

Select a ball at every prescribed upper scale using a uniform real exponent d.
If a pointed limit had zero d-dimensional measure on the closed ball of
radius two, a finite cover of small cost would contradict the selection.
The proof applies to arbitrary subsets. In particular the centers used in
a refinement are chosen in the original subset, without assuming that
ambient centers of covering balls belong to it.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

namespace RichBlowup

variable {d : ℝ≥0}

/-- A finite cover on the scale of the limit provides a refinement in the
original space. The comparison only needs pairwise distances and density. -/
theorem transfer {Y Z X : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace X]
    {q : Y} {r ε : ℝ} (hr : 0 < r) (o : Z)
    {I : Finset ℕ} {z : ℕ → Z} {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j ∧ s j < 1/8)
    (hc : closedBall o 2 ⊆ ⋃ j ∈ I, ball (z j) (s j))
    (hcost : (∑ j ∈ I, (s j)^(d:ℝ)) < 1/((4:ℝ)^(d:ℝ)))
    (hε : ∀ j : I, ε < s j / 3)
    (e : Y → X) (he : ∀ x y, dist (e x) (e y) = dist x y / r)
    (F : Z → X)
    (hd : ∀ x ∈ closedBall o 2, ∀ y ∈ closedBall o 2,
      |dist (F x) (F y) - dist x y| ≤ ε)
    (hn : ∀ x ∈ closedBall (e q) 1, ∃ y ∈ closedBall o 2, dist (F y) x ≤ ε) :
    Refinable q r d := by
  classical
  let S (j : I) (x : Y) : Prop :=
    ∃ y ∈ closedBall o 2, dist (F y) (e x) ≤ ε ∧ dist y (z j) < s j
  have hS (j : I) : ∃ a : Y, ∀ x, S j x → S j a := by
    by_cases h : ∃ x, S j x
    · exact ⟨h.choose,fun _ _ => h.choose_spec⟩
    exact ⟨q,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose a ha using hS
  let B : Family Y := { ι := I, center := a, radius := fun j => 4 * s j * r }
  refine ⟨B,?_,?_,?_⟩
  · intro j
    change 0 < 4 * s j.val * r ∧ 4 * s j.val * r ≤ r/2
    have h := hs j
    constructor
    · exact mul_pos (mul_pos (by norm_num) h.1) hr
    rw [show r / 2 = (1/2)*r by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [h.2]) hr.le
  · change (∑ j : I, (4 * s j * r)^(d:ℝ)) ≤ _
    have h₄ : 0 < (4:ℝ)^(d:ℝ) := by positivity
    have hmul : (∑ j : I, (s j)^(d:ℝ)) * (4:ℝ)^(d:ℝ) ≤ 1 := by
      rw [← Finset.sum_coe_sort] at hcost
      exact ((lt_div_iff₀ h₄).mp hcost).le
    calc
      _ = ∑ j : I, ((s j)^(d:ℝ) * (4:ℝ)^(d:ℝ)) * r^(d:ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.mul_rpow (mul_nonneg (by norm_num) (hs j).1.le) hr.le,
          Real.mul_rpow (by norm_num) (hs j).1.le,mul_comm ((4:ℝ)^(d:ℝ))]
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) hmul
  intro x hx
  have hx' : e x ∈ closedBall (e q) 1 :=
    mem_closedBall.mpr (by rw [he]; exact (div_le_one hr).mpr (mem_closedBall.mp hx))
  obtain ⟨u,hu,hux⟩ := hn (e x) hx'
  obtain ⟨j,hj,hju⟩ := mem_iUnion₂.mp (hc hu)
  let k : I := ⟨j,hj⟩
  obtain ⟨v,hv,hva,hjv⟩ := ha k x ⟨u,hu,hux,mem_ball.mp hju⟩
  refine ⟨k,?_⟩
  change dist x (a k) ≤ 4 * s j * r
  rw [← div_le_iff₀ hr,← he]
  have h₁ := dist_triangle4 (e x) (F u) (F v) (e (a k))
  rw [dist_comm (e x) (F u)] at h₁
  have h₂ := dist_triangle_right u v (z j)
  change dist v (z j) < s j at hjv
  have h₃ : ε < s j / 3 := hε k
  linarith only [h₁,h₂,h₃,(hs j).1,hux,hva,mem_ball.mp hju,hjv,(abs_le.mp (hd u hu v hv)).2]

/-- The selected balls force positive d-dimensional measure on the
closed radius-two ball of any proper pointed limit. -/
theorem limit_measure {Z : Type*} [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {o : Z}
    {Y : Type*} [MetricSpace Y] {A : ℕ → Set Y} {q : ∀ i, A i}
    {r : ℕ → Set.Ioi (0:ℝ)}
    (hd : 0 < (d:ℝ)) (h : ∀ i, ¬ Refinable (q i) (r i).val d)
    (P : PointedLimit o (fun i => Rescaling Y (r i)) (fun i => ⟨(q i).val⟩)) :
    Measure.hausdorffMeasure (d:ℝ) (closedBall o 2) ≠ 0 := by
  intro hzero
  obtain ⟨I,z,s,hs,hc,hcost⟩ := compact_null_cover_real
    (isCompact_closedBall o 2) (nonempty_closedBall.mpr (by norm_num)) hd hzero
    (by norm_num : (0:ℝ) < 1/8) (by positivity : (0:ℝ) < 1/((4:ℝ)^(d:ℝ)))
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : I, ε < s j / 3 :=
    eventually_all.mpr fun j =>
      (eventually_lt_nhds (show 0 < s j / 3 from div_pos (hs j).1 (by norm_num))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε,hε,hε'⟩ := (he.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨i,hi,hi'⟩ := ((P.distortion 2 (by norm_num) ε hε'.1).and
    (P.dense 1 zero_lt_one ε hε'.1)).exists
  let e : A i → Rescaling Y (r i) := fun a => ⟨a.val⟩
  apply h i
  refine transfer (r i).property o hs hc hcost hε e (fun _ _ => rfl) (P.sample i) hi ?_
  intro x hx
  obtain ⟨u,hu,hux⟩ := hi' x hx
  exact ⟨u,closedBall_subset_closedBall (by linarith [hε'.2] : 1+ε ≤ 2) hu,hux⟩

end RichBlowup

/-- At arbitrarily small prescribed scales there are centers and radii
for which every proper pointed subsequential limit has dimension greater
than m. The strict lower bound on the dimensions of the subsets is
uniform through the real exponent d. -/
theorem rich_blowup {Y : Type} [MetricSpace Y] [ProperSpace Y] {m : ℕ}
    (A : ℕ → Set Y) {d : ℝ≥0} (hd : (m:ℝ) < d)
    (hA : ∀ i, (d:ℝ≥0∞) < dimH (A i)) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ (q : ℕ → Y) (r : ℕ → Set.Ioi (0:ℝ)), (∀ i, q i ∈ A i) ∧
      (∀ i, (r i).val < t i) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (Z : Type) [MetricSpace Z] [ProperSpace Z] (o : Z),
        PointedLimit o (fun i => Rescaling Y (r (φ i))) (fun i => ⟨q (φ i)⟩) →
        (m:ℝ≥0∞) < dimH (Set.univ : Set Z) := by
  choose q r hr h using fun i => RichBlowup.select_ball (hA i) (ht i)
  refine ⟨fun i => (q i).val,r,fun i => (q i).property,hr,?_⟩
  intro φ _ Z _ _ o P
  borelize Z
  have hp : 0 < (d:ℝ) := (Nat.cast_nonneg m).trans_lt hd
  have hμ := RichBlowup.limit_measure (A := fun i => A (φ i)) (q := fun i => q (φ i))
    (r := fun i => r (φ i)) hp (fun i => h (φ i)) P
  have hmd : (m:ℝ≥0∞) < d := by exact_mod_cast hd
  exact hmd.trans_le ((le_dimH_of_hausdorffMeasure_ne_zero (d:=d) hμ).trans
    (dimH_mono (subset_univ _)))

end CheegerColding
