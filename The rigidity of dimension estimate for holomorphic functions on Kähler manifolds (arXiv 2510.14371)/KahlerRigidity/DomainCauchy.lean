import KahlerRigidity.DomainShift
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The integrated cost in the weighted estimate

An integral of the pointwise error, possibly concentrated on a small
set, suffices for the dual estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


theorem cost_cauchy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {E G f : Y → ℝ} (hE : Integrable E μ) (hG : Integrable G μ) (hf : Integrable f μ)
    (h₁ : ∀ x, 0 ≤ E x) (h₂ : ∀ x, 0 ≤ G x)
    (h : ∀ x, f x ^ 2 ≤ E x * G x) :
    (∫ x, f x ∂μ)^2 ≤ (∫ x, E x ∂μ) * ∫ x, G x ∂μ := by
  have hp (t : ℝ) : 0 ≤ (∫ x, E x ∂μ) * (t*t) + (2*(∫ x, f x ∂μ))*t + ∫ x, G x ∂μ := by
    have hi : Integrable (fun x => E x * (t*t) + 2*f x*t) μ :=
      (hE.mul_const _).add ((hf.const_mul _).mul_const _)
    rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hE.mul_const _) ((hf.const_mul _).mul_const _),
      ← integral_add hi hG]
    apply integral_nonneg
    intro x
    change 0 ≤ E x * (t*t) + 2 * f x * t + G x
    have hh : (2*f x*t)^2 ≤ (E x*(t*t) + G x)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (h x) (sq_nonneg t),
        sq_nonneg (E x*(t*t) - G x)]
    have hnn := add_nonneg (mul_nonneg (h₁ x) (mul_self_nonneg t)) (h₂ x)
    have hl := sq_le_sq.mp hh
    rw [abs_of_nonneg hnn] at hl
    linarith only [(abs_le.mp hl).1]
  have he := discrim_le_zero hp
  unfold discrim at he
  linarith

theorem integrable_laplacian_sq (hθ : ContMDiff Iᵣ R ∞ θ) (hφ : ContMDiff Iᵣ R ∞ φ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b) :
    Integrable (fun x => ‖weightedLaplacian K θ a b x‖^2 * Real.exp (-φ x)) g.volumeMeasure := by
  have hL := weightedLaplacian_smooth K hθ ha hb
  have hc := weightedLaplacian_support K θ ha hb ca cb
  apply ((hL.continuous.norm.pow 2).mul hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro x hx
  exact subset_tsupport _ fun he => hx (by simp [he])

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
