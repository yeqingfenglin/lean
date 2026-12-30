import Applications.ConePole

/-!
# Local pointwise consequences of a weighted approximation bound

The arguments use only local holomorphicity, a scale-invariant mean
estimate and a bound on the weight on the ball where a value is tested.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

open UniformWeight RiemannianMetric

variable {q x : X} {R r s a c A B L C M ε : ℝ} {u χ φ : X → ℝ} {f : X → ℂ}


def error (f : X → ℂ) (χ φ : X → ℝ) (y : X) :=
  ‖f y - (χ y : ℂ)‖^2 * Real.exp (-φ y)

omit [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem error_nonneg (f : X → ℂ) (χ φ : X → ℝ) (y : X) : 0 ≤ error f χ φ y := by
  unfold error
  positivity

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Local mean inequality for arbitrary balls in complex dimension n. -/
def LocalMean (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (μ : Measure X) (H : ℝ) : Prop :=
  ∀ (y : X) (r : ℝ), 0 < r → ∀ F : X → ℂ,
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) F (ball y r) →
    IntegrableOn (fun z => ‖F z‖^2) (ball y r) μ →
    r^(2*n)*‖F y‖^2 ≤ H * ∫ z in ball y r, ‖F z‖^2 ∂μ

/-- Normalized approximation estimate on an open domain. -/
structure Approximation (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (μ : Measure X)
    (Ω : Set X) (R E : ℝ) (f : X → ℂ) (χ φ : X → ℝ) : Prop where
  holo : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f Ω
  integrable : IntegrableOn (error f χ φ) Ω μ
  bound : (∫ z in Ω, error f χ φ z ∂μ) ≤ E * R^(2*n)

variable {μ : Measure X} {Ω : Set X} {H U E : ℝ}

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Approximation.local_bound (h : Approximation n μ Ω R E f χ φ)
    (hχ : Continuous χ) (hs : ball x r ⊆ Ω) (hw : ∀ y ∈ ball x r, φ y ≤ U) :
    IntegrableOn (fun y => ‖f y - (χ y : ℂ)‖^2) (ball x r) μ ∧
    (∫ y in ball x r, ‖f y - (χ y : ℂ)‖^2 ∂μ) ≤
      Real.exp U * (E * R^(2*n)) := by
  have hj := (h.integrable.mono_set hs).const_mul (Real.exp U)
  have he (y : X) (hy : y ∈ ball x r) :
      ‖f y - (χ y : ℂ)‖^2 ≤ Real.exp U * error f χ φ y := by
    unfold error
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_exp_iff.mpr (by linarith only [hw y hy]))
  have hi : IntegrableOn (fun y => ‖f y - (χ y : ℂ)‖^2) (ball x r) μ := by
    refine hj.mono' ?_ ?_
    · exact (((h.holo.continuousOn.mono hs).sub
        (Complex.continuous_ofReal.comp_continuousOn hχ.continuousOn)).norm.pow 2).aestronglyMeasurable
          measurableSet_ball
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he y hy
  refine ⟨hi,(setIntegral_mono_on hi hj measurableSet_ball he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set h.integrable (Eventually.of_forall (error_nonneg f χ φ))
      (Eventually.of_forall hs)).trans h.bound) (Real.exp_pos _).le

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Approximation.point (h : Approximation n μ Ω R E f χ φ)
    (hχ : Continuous χ) (hH : 0 < H) (hmean : LocalMean n μ H)
    (hR : 0 < R) (hr : 0 < r) (hs : ball x (r*R) ⊆ Ω)
    (hw : ∀ y ∈ ball x (r*R), φ y ≤ U)
    (hc : ∀ y ∈ ball x (r*R), χ y = a) :
    r^(2*n) * ‖f x - (a:ℂ)‖^2 ≤ H * (Real.exp U * E) := by
  obtain ⟨hi,he⟩ := h.local_bound hχ hs hw
  let F := fun y => f y - (a:ℂ)
  have heq : (fun y => ‖F y‖^2) =ᵐ[μ.restrict (ball x (r*R))]
      (fun y => ‖f y - (χ y:ℂ)‖^2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hc y hy]
  have hf := hmean x _ (mul_pos hr hR) F
    ((h.holo.mono hs).sub mdifferentiableOn_const) (hi.congr heq.symm)
  rw [integral_congr_ae heq,mul_pow,mul_right_comm] at hf
  apply le_of_mul_le_mul_right _ (pow_pos hR (2*n))
  exact hf.trans ((mul_le_mul_of_nonneg_left he hH.le).trans_eq (by ring))

end ConePole

end CheegerColding.ConePotential
