import HessianEstimates.Operator
import HessianEstimates.BrezisMerle

/-!
# The classical Euclidean specialization

The hypotheses about isocapacity and comparison are independent potential
theory inputs. The classical model has no abstract Hessian or mass parameter.
The approximation is constant, and boundedness of the domain gives the
compact set required in the approximation argument.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set Filter
open scoped ENNReal

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}

/-- Smooth interior potentials with continuous boundary values and finite mass. -/
structure Regular (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) : Prop where
  admissible : Admissible Ω k u
  continuous : ContinuousOn u (closure Ω)
  integrable : IntegrableOn (S k u) Ω

/-- The comparison inequality of Theorem 2.2 and Remark 2.3, with a
positive shift of the upper boundary datum. -/
def Comparison (Ω : Set (Space n)) (k : ℕ) : Prop :=
  ∀ f g : Space n → ℝ, Regular Ω k f → Regular Ω k g →
    (∀ x ∈ frontier Ω, g x ≤ f x) → ∀ δ : ℝ, 0 < δ →
    (hessianMeasure Ω k g).real {x ∈ Ω | f x + δ < g x} ≤
      (hessianMeasure Ω k f).real {x ∈ Ω | f x + δ < g x}

theorem Regular.smul (hu : Regular Ω k u) (hΩ : IsOpen Ω) {t : ℝ} (ht : 0 < t) :
    Regular Ω k (t • u) := by
  have he (x : Space n) (hx : x ∈ Ω) (j : ℕ) :=
    S_smul t j ((hu.admissible.1 x hx).contDiffAt (hΩ.mem_nhds hx))
  refine ⟨⟨hu.admissible.1.const_smul t, ?_⟩, hu.continuous.const_smul t, ?_⟩
  · intro j hj hjk x hx
    rw [he x hx j]
    exact mul_nonneg (pow_pos ht j).le (hu.admissible.2 j hj hjk x hx)
  · apply (hu.integrable.integrable.const_mul (t ^ k)).congr
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (he x hx k).symm

/-- Finite-mass classical tests in the definition of relative capacity. -/
structure Test (Ω : Set (Space n)) (k : ℕ) where
  v : Space n → ℝ
  regular : Regular Ω k v
  range : ∀ x ∈ Ω, v x ∈ Ioo (-1 : ℝ) 0
  boundary : ∀ x ∈ frontier Ω, v x ≤ 0

theorem test_nonempty (Ω : Set (Space n)) (hk : 0 < k) : Nonempty (Test Ω k) := by
  refine ⟨⟨fun _ => -1/2, ⟨⟨contDiffOn_const, ?_⟩, continuousOn_const, ?_⟩, ?_, ?_⟩⟩
  · intro j hj _ x _
    exact (S_const hj _ x).ge
  · rw [show S k (fun _ : Space n => -1 / 2) = fun _ => 0 from funext (S_const hk _)]
    exact integrableOn_zero
  · intro x _
    norm_num [Ioo]
  · intro x _
    norm_num

def tests (Ω : Set (Space n)) (k : ℕ) : Tests (Space n) (Test Ω k) where
  value i := Ω.indicator (-i.v)
  hessian i := hessianMeasure Ω k i.v
  finite i := finite_hessianMeasure i.regular.integrable
  range i x := by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, Pi.neg_apply]
      exact ⟨neg_nonneg.mpr (i.range x hx).2.le, neg_le.mp (i.range x hx).1.le⟩
    · simp [indicator_of_notMem hx]

/-- The comparison set is exactly the one in the classical comparison
principle. The zero extensions introduce no points outside the domain. -/
private theorem comparison_set (i : Test Ω k) (t : ℝ) {δ : ℝ} (hd : 0 < δ) :
    {x | t * (tests Ω k).value i x + δ < Ω.indicator (-u) x} =
      {x ∈ Ω | u x + δ < (t • i.v) x} := by
  ext x
  by_cases hx : x ∈ Ω
  · simp only [tests, indicator_of_mem hx, mem_ofPred_eq, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, hx, true_and]
    constructor <;> intro h <;> linarith
  · simp [tests, hx, hd.not_gt]

/-- A concrete instance of the analytic approximation argument for a
zero-boundary classical function. -/
def data (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : Regular Ω k u)
    (hz : ∀ x ∈ frontier Ω, u x = 0) (hc : Comparison Ω k) :
    ComparisonData (Space n) k (tests Ω k) where
  w _ := Ω.indicator (-u)
  measurable _ := by
    classical
    rw [← piecewise_eq_indicator]
    exact hu.admissible.1.continuousOn.neg.measurable_piecewise
      continuous_zero.continuousOn hΩ.measurableSet
  mono _ := monotone_const
  measures _ := hessianMeasure Ω k u
  finite _ := finite_hessianMeasure hu.integrable
  limit := hessianMeasure Ω k u
  limit_finite := finite_hessianMeasure hu.integrable
  interior δ hd := by
    refine ⟨closure Ω, hb.isCompact_closure, ?_⟩
    intro _ x hx
    apply subset_closure
    by_contra hx'
    change δ < Ω.indicator (-u) x at hx
    rw [indicator_of_notMem hx'] at hx
    exact hd.not_gt hx
  upper _ _ _ he := Eventually.of_forall fun _ => le_add_of_nonneg_right he.le
  compare i t δ ht hd _ := by
    rw [comparison_set i t hd]
    have h := hc u (t • i.v) hu (i.regular.smul hΩ ht) (by
      intro x hx
      rw [hz x hx, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (i.boundary x hx)) δ hd
    rw [hessianMeasure_smul hΩ i.regular.admissible.1 k ht,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (pow_pos ht k).le] at h
    exact h

theorem depth_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : Regular Ω k u)
    (hz : ∀ x ∈ frontier Ω, u x = 0) (hc : Comparison Ω k)
    {x : Space n} (hx : x ∈ Ω) :
    (data hΩ hb hu hz hc).depth x = ENNReal.ofReal (-u x) := by
  simp [ComparisonData.depth, data, indicator_of_mem hx]

end HessianEstimates.Classical

