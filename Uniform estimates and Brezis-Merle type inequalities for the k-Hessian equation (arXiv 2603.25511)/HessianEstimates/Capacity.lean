import HessianEstimates.Tails

/-!
# The capacity comparison step (2.1)

We work on the domain itself (one can take a subtype), writing positive depths
`w j = -uⱼ` and `v = -test`. The limit depth may take the value infinity.
The capacity is a supremum over test measures, as in Section 2. This approach
does not need an additional existence assumption for an extremal function.

The input from Hessian potential theory is explicit in `ComparisonData`. In
particular no estimate on the capacity of a sublevel set is an assumption.
-/

noncomputable section
namespace HessianEstimates
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

/-- Families of normalized test potentials (with sign reversed) and their
finite Hessian measures. The test index need not enumerate distinct functions. -/
structure Tests (X : Type*) [MeasurableSpace X] (I : Type*) where
  value : I → X → ℝ
  hessian : I → Measure X
  finite : ∀ i, IsFiniteMeasure (hessian i)
  range : ∀ i x, value i x ∈ Icc (0 : ℝ) 1

variable {I : Type*}

/-- Real-valued capacity on sets with a bounded family of test masses.
Boundedness on the level sets in (2.1) is proved below. -/
def Tests.capacity (T : Tests X I) (A : Set X) : ℝ :=
  ⨆ i : I, (T.hessian i).real A

/-- An increasing sequence of depths, compact containment away from the
boundary, the compact-set upper bound from weak convergence, and comparison
with positive multiples of all normalized tests. -/
structure ComparisonData (X : Type*) [MeasurableSpace X] [TopologicalSpace X]
    (k : ℕ) (T : Tests X I) where
  w : ℕ → X → ℝ
  measurable : ∀ j, Measurable (w j)
  mono : ∀ x, Monotone fun j => w j x
  measures : ℕ → Measure X
  finite : ∀ j, IsFiniteMeasure (measures j)
  limit : Measure X
  limit_finite : IsFiniteMeasure limit
  interior : ∀ δ : ℝ, 0 < δ → ∃ K : Set X, IsCompact K ∧ ∀ j, {x | δ < w j x} ⊆ K
  upper : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, (measures j).real K ≤ limit.real K + ε
  compare : ∀ (i : I) (t δ : ℝ), 0 < t → 0 < δ → ∀ j,
    t ^ k * (T.hessian i).real {x | t * T.value i x + δ < w j x} ≤
      (measures j).real {x | t * T.value i x + δ < w j x}

namespace ComparisonData
variable [TopologicalSpace X] {k : ℕ} {T : Tests X I} (D : ComparisonData X k T)

/-- The increasing limit, including infinite values. -/
def depth (x : X) : ℝ≥0∞ := ⨆ j, ENNReal.ofReal (D.w j x)

theorem measurable_depth : Measurable D.depth :=
  Measurable.iSup (fun j => (D.measurable j).ennreal_ofReal)

/-- The strict sublevel set for the original potential. -/
def level (t : ℝ) := {x | ENNReal.ofReal t < D.depth x}

theorem mem_level {t : ℝ} (ht : 0 ≤ t) (x : X) :
    x ∈ D.level t ↔ ∃ j, t < D.w j x := by
  simp only [level, depth, mem_ofPred_eq, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

/-- Approximation of a strict sublevel set from inside by a single increasing
sequence. Both the approximant and the margin vary. -/
theorem level_eq_union {t : ℝ} (ht : 0 ≤ t) :
    D.level t = ⋃ j : ℕ, {x | t + 1 / ((j : ℝ) + 1) < D.w j x} := by
  ext x
  rw [D.mem_level ht, mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hj)
    refine ⟨max m j, ?_⟩
    have hd : 1 / ((max m j : ℕ) + (1 : ℝ)) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left _ _)
    exact lt_of_lt_of_le (by linarith) (D.mono x (le_max_right m j))
  · rintro ⟨j, hj⟩
    change t + 1 / ((j : ℝ) + 1) < D.w j x at hj
    exact ⟨j, lt_trans (lt_add_of_pos_right _ (by positivity)) hj⟩

/-- Bound the mass of one inner approximant by comparison with every later
approximant and then the compact-set upper bound. -/
theorem inner_bound (i : I) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) (j : ℕ) :
    t ^ k * (T.hessian i).real {x | t + δ < D.w j x} ≤ D.limit.real univ := by
  let _ := T.finite i
  let _ := D.limit_finite
  obtain ⟨K, hK, hin⟩ := D.interior δ hd
  by_contra! bad
  let ε := (t ^ k * (T.hessian i).real {x | t + δ < D.w j x} - D.limit.real univ) / 2
  obtain ⟨m, hm, hlim⟩ := ((eventually_ge_atTop j).and
    (D.upper K hK ε (by unfold ε; linarith))).exists
  let _ := D.finite m
  have hi : {x | t + δ < D.w j x} ⊆ {x | t * T.value i x + δ < D.w m x} := by
    intro x hx
    have hv : t * T.value i x ≤ t := mul_le_of_le_one_right ht.le (T.range i x).2
    exact lt_of_le_of_lt (add_le_add_left hv δ) (lt_of_lt_of_le hx (D.mono x hm))
  have ho : {x | t * T.value i x + δ < D.w m x} ⊆ K := by
    intro x hx
    exact hin m (lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg ht.le (T.range i x).1)) hx)
  have hle := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := T.hessian i) hi)
    (pow_nonneg ht.le k)).trans ((D.compare i t δ ht hd m).trans ((measureReal_mono ho).trans hlim))
  have hK' := measureReal_mono (μ := D.limit) (subset_univ K)
  unfold ε at hle
  linarith

/-- The estimate before taking the supremum over the capacity tests. -/
theorem test_bound (i : I) {t : ℝ} (ht : 0 < t) :
    (T.hessian i).real (D.level t) ≤ D.limit.real univ / t ^ k := by
  let _ := T.finite i
  let A (j : ℕ) := {x | t + 1 / ((j : ℝ) + 1) < D.w j x}
  have hm : Monotone A := by
    intro j m hjm x hx
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact lt_of_le_of_lt (add_le_add_right hle t) (lt_of_lt_of_le hx (D.mono x hjm))
  rw [D.level_eq_union ht.le]
  have hl : Tendsto (fun j => (T.hessian i).real (A j)) atTop
      (𝓝 ((T.hessian i).real (⋃ j, A j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  apply le_of_tendsto hl
  filter_upwards with j
  rw [le_div_iff₀ (pow_pos ht k), mul_comm]
  exact D.inner_bound i ht (by positivity : 0 < 1 / ((j : ℝ) + 1)) j

theorem bounded_tests {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun i => (T.hessian i).real (D.level t)) :=
  ⟨D.limit.real univ / t ^ k, forall_mem_range.mpr fun i => D.test_bound i ht⟩

/-- Equation (2.1), equivalently `Cap(Kₜ) ≤ M / t^k`. -/
theorem capacity_bound [Nonempty I] {t : ℝ} (ht : 0 < t) :
    T.capacity (D.level t) ≤ D.limit.real univ / t ^ k :=
  ciSup_le (fun i => D.test_bound i ht)

theorem capacity_nonneg [Nonempty I] {t : ℝ} (ht : 0 < t) :
    0 ≤ T.capacity (D.level t) :=
  measureReal_nonneg.trans (le_ciSup (D.bounded_tests ht) (Classical.arbitrary I))

end ComparisonData
end HessianEstimates

