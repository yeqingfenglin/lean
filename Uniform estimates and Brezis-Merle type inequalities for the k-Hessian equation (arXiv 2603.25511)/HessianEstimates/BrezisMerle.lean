import HessianEstimates.Capacity

/-!
# From isocapacity to the two estimates of Section 2

The hypotheses on *arbitrary* sets below are the two external inputs of
Theorem 2.1 (Xiao–Zhang), restricted to sets of finite capacity. The test
supremum is evaluated only after proving boundedness. A zero capacity set
has zero volume, avoiding division by zero in the exponential formula.

`μ` represents Lebesgue measure on the domain. The independent positive
measure `D.limit` represents the Hessian measure. In particular its mass
can be concentrated on a set of zero Lebesgue measure.
-/

noncomputable section
namespace HessianEstimates
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X I : Type*} [MeasurableSpace X]

def PowerIsocapacity (μ : Measure X) (T : Tests X I) (C b : ℝ) : Prop :=
  ∀ A : Set X, BddAbove (range fun i => (T.hessian i).real A) →
    μ.real A ≤ C * T.capacity A ^ b

def ExpIsocapacity (μ : Measure X) (T : Tests X I) (C α b : ℝ) : Prop :=
  ∀ A : Set X, BddAbove (range fun i => (T.hessian i).real A) →
    μ.real A = 0 ∨ (0 < T.capacity A ∧
      μ.real A * Real.exp (α * T.capacity A ^ (-b)) ≤ C)

namespace ComparisonData
variable [TopologicalSpace X] {k : ℕ} {T : Tests X I} (D : ComparisonData X k T)
  {μ : Measure X} [IsFiniteMeasure μ] {C α l b p : ℝ}

/-- The normalization in the two parts of Theorem 1.1. -/
def scale : ℝ := D.limit.real univ ^ (k : ℝ)⁻¹

def normalized (x : X) := (D.depth x).toReal / D.scale

theorem scale_pos (hM : 0 < D.limit.real univ) : 0 < D.scale :=
  Real.rpow_pos_of_pos hM _

theorem measurable_normalized : Measurable D.normalized :=
  D.measurable_depth.ennreal_toReal.div_const _

theorem normalized_nonneg (x : X) : 0 ≤ D.normalized x :=
  div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg measureReal_nonneg _)

variable [Nonempty I]

/-- Each set contained in all deep levels is polar. This justifies use of
the real representative in the integrals even for an unbounded limit. -/
theorem polar (hk : 0 < k) {A : Set X} (hA : ∀ t : ℝ, 0 < t → A ⊆ D.level t) :
    BddAbove (range fun i => (T.hessian i).real A) ∧ T.capacity A = 0 := by
  have hzero : ∀ i, (T.hessian i).real A = 0 := by
    intro i
    let _ := T.finite i
    have ht : Tendsto (fun t : ℝ => D.limit.real univ * t ^ (-(k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < (k : ℝ) by positivity)).const_mul
        (D.limit.real univ)
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact (measureReal_mono (hA t ht)).trans (D.test_bound i ht)
  simp [Tests.capacity, hzero]

theorem finite_ae (hk : 0 < k)
    (hnull : ∀ A : Set X, BddAbove (range fun i => (T.hessian i).real A) →
      T.capacity A = 0 → μ.real A = 0) :
    ∀ᵐ x ∂μ, D.depth x ≠ ∞ := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have h := D.polar hk (A := {x | ¬D.depth x ≠ ∞}) (by
    intro t _ x hx
    change ENNReal.ofReal t < D.depth x
    rw [not_not.mp hx]
    exact ENNReal.ofReal_lt_top)
  exact hnull _ h.1 h.2

omit [Nonempty I] in
theorem normalized_level {t : ℝ} (ht : 0 < t) (hM : 0 < D.limit.real univ) :
    {x | t < D.normalized x} ⊆ D.level (t * D.scale) := by
  intro x hx
  have hx' := (lt_div_iff₀ (D.scale_pos hM)).mp hx
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_pos ht (D.scale_pos hM)).le).mpr hx'
  exact h.trans_le ENNReal.ofReal_toReal_le

theorem scaled_capacity (hk : 0 < k) (hM : 0 < D.limit.real univ) {t : ℝ} (ht : 0 < t) :
    T.capacity (D.level (t * D.scale)) ≤ (t ^ k)⁻¹ := by
  refine (D.capacity_bound (mul_pos ht (D.scale_pos hM))).trans ?_
  rw [mul_pow, show D.scale ^ k = D.limit.real univ from
    Real.rpow_inv_natCast_pow measureReal_nonneg hk.ne']
  exact le_of_eq (by field_simp)

/-- The weak endpoint, with exponent `k b`. Take `b = n / (n - 2k)`. -/
theorem weak_bound (hk : 0 < k) (hM : 0 < D.limit.real univ) (hC : 0 ≤ C)
    (hb : 0 < b) (iso : PowerIsocapacity μ T C b) {t : ℝ} (ht : 0 < t) :
    μ.real {x | t < D.normalized x} ≤ C * t ^ (-((k : ℝ) * b)) := by
  have ht' := mul_pos ht (D.scale_pos hM)
  refine (measureReal_mono (D.normalized_level ht hM)).trans
    ((iso _ (D.bounded_tests ht')).trans ?_)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast_mul ht.le, ← Real.inv_rpow (pow_pos ht k).le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (D.capacity_nonneg ht') (D.scaled_capacity hk hM ht) hb.le) hC

/-- The strong subcritical estimate. The explicit constant is finite for
`p < k b`; the case of equality is excluded for a substantive reason
proved in `HessianEstimates.Endpoint`. -/
theorem strong_below_endpoint (hk : 0 < k) (hM : 0 < D.limit.real univ)
    (hC : 0 ≤ C) (hb : 0 < b) (iso : PowerIsocapacity μ T C b)
    (hp : 0 < p) (hpq : p < k * b) :
    (∀ᵐ x ∂μ, D.depth x ≠ ∞) ∧ Integrable (fun x => D.normalized x ^ p) μ ∧
      (∫ x, D.normalized x ^ p ∂μ) ≤ μ.real univ + C * p / (k * b - p) := by
  refine ⟨D.finite_ae hk ?_, moment_of_weak_bound D.measurable_normalized
    D.normalized_nonneg hC hp hpq (fun _ ht => D.weak_bound hk hM hC hb iso ht)⟩
  intro A hA hz
  apply le_antisymm _ measureReal_nonneg
  simpa [hz, Real.zero_rpow hb.ne'] using iso A hA

/-- A zero-mass function has zero depth almost everywhere. -/
theorem zero_depth (hM : D.limit.real univ = 0)
    (hnull : ∀ A : Set X, BddAbove (range fun i => (T.hessian i).real A) →
      T.capacity A = 0 → μ.real A = 0) :
    ∀ᵐ x ∂μ, D.depth x = 0 := by
  have hl (j : ℕ) : ∀ᵐ x ∂μ, x ∉ D.level (1 / ((j : ℝ) + 1)) := by
    have ht : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have he := D.capacity_bound ht
    rw [hM, zero_div] at he
    have h := hnull _ (D.bounded_tests ht) (le_antisymm he (D.capacity_nonneg ht))
    simpa only [ae_iff, not_not, ofPred_mem_eq] using
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h)
  filter_upwards [ae_all_iff.mpr hl] with x hx
  by_contra hn
  obtain ⟨j, hj⟩ := (D.mem_level le_rfl x).mp (by
    change ENNReal.ofReal 0 < D.depth x
    simpa using (pos_iff_ne_zero.mpr hn))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hj
  exact hx m ((D.mem_level (by positivity) x).mpr ⟨j, hm⟩)

/-- The non-normalized strong estimate for the real representative. It also
includes the zero-mass case. For `p ≥ 1` the left hand side is the Lᵖ norm. -/
theorem lp_below_endpoint (hk : 0 < k) (hC : 0 ≤ C) (hb : 0 < b)
    (iso : PowerIsocapacity μ T C b) (hp : 0 < p) (hpq : p < k * b) :
    (∀ᵐ x ∂μ, D.depth x ≠ ∞) ∧ Integrable (fun x => (D.depth x).toReal ^ p) μ ∧
    (∫ x, (D.depth x).toReal ^ p ∂μ) ^ p⁻¹ ≤
      (μ.real univ + C * p / (k * b - p)) ^ p⁻¹ * D.scale := by
  rcases (measureReal_nonneg (μ := D.limit) (s := univ)).eq_or_lt with hz | hM
  · have he := D.zero_depth (μ := μ) hz.symm (by
      intro A hA ha
      apply le_antisymm _ measureReal_nonneg
      simpa [ha, Real.zero_rpow hb.ne'] using iso _ hA)
    have h0 : (fun x => (D.depth x).toReal ^ p) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [he] with x hx
      simp [hx, Real.zero_rpow hp.ne']
    refine ⟨?_, (integrable_zero _ _ _).congr h0.symm, ?_⟩
    · filter_upwards [he] with x hx
      simp [hx]
    · rw [integral_congr_ae h0, integral_zero, Real.zero_rpow (inv_ne_zero hp.ne')]
      exact mul_nonneg (Real.rpow_nonneg
        (add_nonneg measureReal_nonneg (div_nonneg (mul_nonneg hC hp.le)
          (sub_nonneg.mpr hpq.le))) _) (Real.rpow_nonneg measureReal_nonneg _)
  obtain ⟨hf, hi, hle⟩ := D.strong_below_endpoint hk hM hC hb iso hp hpq
  have hS := D.scale_pos hM
  have he : (fun x => (D.depth x).toReal ^ p) =
      fun x => D.normalized x ^ p * D.scale ^ p := by
    ext x
    rw [← Real.mul_rpow (D.normalized_nonneg x) hS.le, normalized, div_mul_cancel₀ _ hS.ne']
  rw [he]
  refine ⟨hf, hi.mul_const _, ?_⟩
  rw [integral_mul_const, Real.mul_rpow
    (integral_nonneg (fun x => Real.rpow_nonneg (D.normalized_nonneg x) _))
    (Real.rpow_nonneg hS.le _), Real.rpow_rpow_inv hS.le hp.ne']
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg (fun x => Real.rpow_nonneg (D.normalized_nonneg x) _))
      hle (inv_nonneg.mpr hp.le)) hS.le

omit [IsFiniteMeasure μ] in
/-- Exponential decay of strict sublevels. This is an estimate on the actual
distribution function, including the possible infinite values. -/
theorem critical_tail (hk : 0 < k) (hM : 0 < D.limit.real univ)
    (hC : 0 ≤ C) (ha : 0 < α) (hb : 0 < b)
    (iso : ExpIsocapacity μ T C α b) {t : ℝ} (ht : 0 < t) :
    μ.real (D.level (t * D.scale)) ≤ C * Real.exp (-α * t ^ ((k : ℝ) * b)) := by
  rcases iso _ (D.bounded_tests (mul_pos ht (D.scale_pos hM))) with hz | ⟨hc, hv⟩
  · rw [hz]; positivity
  have hle : t ^ ((k : ℝ) * b) ≤ T.capacity (D.level (t * D.scale)) ^ (-b) := by
    have h := Real.rpow_le_rpow_of_nonpos hc (D.scaled_capacity hk hM ht) (neg_nonpos.mpr hb.le)
    rwa [Real.rpow_neg (inv_nonneg.mpr (pow_pos ht k).le),
      Real.inv_rpow (pow_pos ht k).le, inv_inv, ← Real.rpow_natCast_mul ht.le] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ha.le)) measureReal_nonneg) hv

/-- The critical estimate (1.2), with `b = β / (k+1)` and `C` absorbing
the volume. The inputs are the comparison and approximation data, and
the isocapacitary inequality on arbitrary finite-capacity sets. -/
theorem brezis_merle (hk : 0 < k) (hM : 0 < D.limit.real univ)
    (hC : μ.real univ ≤ C) (hl : 0 < l) (hla : l < α) (hb : 0 < b)
    (iso : ExpIsocapacity μ T C α b) :
    (∀ᵐ x ∂μ, D.depth x ≠ ∞) ∧
    Integrable (fun x => Real.exp (l * D.normalized x ^ ((k : ℝ) * b))) μ ∧
    (∫ x, Real.exp (l * D.normalized x ^ ((k : ℝ) * b)) ∂μ) ≤ α * C / (α - l) := by
  refine ⟨D.finite_ae hk ?_, exponential_of_tail D.measurable_normalized
    D.normalized_nonneg hC hl hla (mul_pos (Nat.cast_pos.mpr hk) hb) ?_⟩
  · intro A hA hz
    exact (iso A hA).resolve_right (fun h => h.1.ne' hz)
  · intro t ht
    exact (measureReal_mono (D.normalized_level ht hM)).trans
      (D.critical_tail hk hM (measureReal_nonneg.trans hC) (hl.trans hla) hb iso ht)

end ComparisonData
end HessianEstimates

