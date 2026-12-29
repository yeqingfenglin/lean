import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A common subsequence for integrals on a compact exhaustion

Each compact space has its own mass bound. We take one subsequence in
a countable product of bounded intervals and use the operator norm
bound to pass from a countable dense family to every continuous test.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open TopologicalSpace

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [BorelSpace K] in
private theorem test_integral_bound (μ : Measure K) [IsFiniteMeasure μ] (f : C(K,ℝ)) :
    |∫ x, f x ∂μ| ≤ ‖f‖ * μ.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)

private theorem test_integral_distance (μ : Measure K) [IsFiniteMeasure μ] (f g : C(K,ℝ)) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ dist f g * μ.real univ := by
  have hi (h : C(K,ℝ)) : Integrable h μ :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  rw [Real.dist_eq,← integral_sub (hi f) (hi g),dist_eq_norm]
  exact test_integral_bound μ (f-g)

private theorem test_cauchy (μ : ℕ → Measure K) [∀ i, IsFiniteMeasure (μ i)]
    {C : ℝ} (hC : ∀ i, (μ i).real univ ≤ C) {g : ℕ → C(K,ℝ)}
    (hg : DenseRange g) (ht : ∀ n, CauchySeq (fun i => ∫ x, g n x ∂μ i)) (f : C(K,ℝ)) :
    CauchySeq (fun i => ∫ x, f x ∂μ i) := by
  have hC₀ : 0 ≤ C := measureReal_nonneg.trans (hC 0)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hg f (ε/(3*(C+1))) (by positivity)
  have hnear (i : ℕ) : dist (∫ x, f x ∂μ i) (∫ x, g n x ∂μ i) < ε/3 := by
    apply (test_integral_distance (μ i) f (g n)).trans_lt
    apply (mul_le_mul_of_nonneg_left (hC i) dist_nonneg).trans_lt
    linarith only [(lt_div_iff₀ (by positivity : 0 < 3*(C+1))).mp hn,
      dist_nonneg (x := f) (y := g n)]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht n) (ε/3) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  have h := dist_triangle4 (∫ x, f x ∂μ i) (∫ x, g n x ∂μ i)
    (∫ x, g n x ∂μ j) (∫ x, f x ∂μ j)
  rw [dist_comm (∫ x, g n x ∂μ j) (∫ x, f x ∂μ j)] at h
  exact h.trans_lt (by linarith only [hnear i,hnear j,hN i hi j hj])

theorem compact_test_subsequence {Y : ℕ → Type*} [∀ j, MetricSpace (Y j)]
    [∀ j, CompactSpace (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    (μ : ℕ → ∀ j, Measure (Y j)) [∀ i j, IsFiniteMeasure (μ i j)]
    (hb : ∀ j, ∃ C : ℝ, ∀ i, (μ i j).real univ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j (f : C(Y j,ℝ)), ∃ a : ℝ,
      Tendsto (fun i => ∫ x, f x ∂μ (φ i) j) atTop (𝓝 a) := by
  choose C hC using hb
  let g (j : ℕ) := denseSeq C(Y j,ℝ)
  let b (k : ℕ × ℕ) := ‖g k.1 k.2‖ * C k.1
  let a (i : ℕ) (k : ℕ × ℕ) := ∫ x, g k.1 k.2 x ∂μ i k.1
  have hmem (i : ℕ) (k : ℕ × ℕ) : a i k ∈ Icc (-(b k)) (b k) :=
    abs_le.mp ((test_integral_bound _ _).trans
      (mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)))
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_pi_infinite
    (fun k => isCompact_Icc (a := -(b k)) (b := b k))).tendsto_subseq (x := a)
    (fun i => hmem i)
  refine ⟨φ,hφ,fun j f => cauchySeq_tendsto_of_complete
    (test_cauchy (fun i => μ (φ i) j) (fun i => hC j (φ i))
      (denseRange_denseSeq _) (fun n => ?_) f)⟩
  exact (tendsto_pi_nhds.mp hv (j,n)).cauchySeq

end CheegerColding
