import Applications.ConePoleTesting
import Applications.ConePoleSup

/-!
# Choosing a radial coefficient and normalizing a separating function
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace CheegerColding.ConePotential.ConePole

variable {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {μ : Measure X} {Ω : Set X} {x q : X} {f : X → ℂ} {χ φ : X → ℝ}
  {R r c s H U E A C V : ℝ}

local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


theorem choose_coefficient (n : ℕ) (Z : ℝ) (hH : 0 < H) (hE : 0 < E) :
    ∃ A : ℝ, 0 < A ∧ Z ≤ A ∧
      H*(Real.exp (11*A/10000)*(E * Real.exp (-(14*A/10000)))) ≤
        (1/100)^(2*n) * (1/4)^2 := by
  let P := (1/100:ℝ)^(2*n) * (1/4)^2
  let b := Real.log (P/(H*E))
  let A := max 1 (max Z (-10000*b/3))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have h₁ : -10000*b/3 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : 11*A/10000 + -(14*A/10000) ≤ b := by linarith
  have hp : 0 < P := by unfold P; positivity
  have h₃ := Real.exp_le_exp.mpr h₂
  unfold b at h₃
  rw [Real.exp_log (by positivity),Real.exp_add,le_div_iff₀ (by positivity)] at h₃
  exact ⟨A,hA,(le_max_left _ _).trans (le_max_right _ _),
    (show H*(Real.exp (11*A/10000)*(E * Real.exp (-(14*A/10000)))) =
      Real.exp (11*A/10000) * Real.exp (-(14*A/10000)) * (H*E) by ring).trans_le h₃⟩

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem normalize (hR : 0 < R) (hf : MDifferentiableOn IC 𝓘(ℂ,ℂ) f (ball q (3*R/5)))
    (h₀ : ‖f q‖ ≤ 1/4) (h₁ : ‖f x - 1‖ ≤ 1/4)
    (hu : ∀ y ∈ ball q (R/2), ‖f y‖ ≤ U) :
    ∃ F : X → ℂ, MDifferentiableOn IC 𝓘(ℂ,ℂ) F (ball q (R/2)) ∧
      F q = 0 ∧ (∀ y ∈ ball q (R/2), ‖F y‖ ≤ 4*U) ∧ 1 ≤ ‖F x‖ := by
  have hsub : ball q (R/2) ⊆ ball q (3*R/5) := ball_subset_ball (by linarith)
  refine ⟨fun y => 2*(f y - f q),mdifferentiableOn_const.mul
    ((hf.mono hsub).sub mdifferentiableOn_const),by simp,?_,?_⟩
  · intro y hy
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [norm_sub_le (f y) (f q),hu y hy,hu q (mem_ball_self (by positivity))]
  · have h₂ := norm_sub_norm_le (1:ℂ) (f x)
    rw [norm_one,norm_sub_rev] at h₂
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [h₀,h₁,h₂,norm_sub_norm_le (f x) (f q)]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem Approximation.at_center (h : Approximation n μ Ω R E f χ φ)
    (hχ : Continuous χ) (hH : 0 < H) (hmean : LocalMean n μ H)
    (hR : 0 < R)
    (hp : H*(Real.exp U * E) ≤ (1/100)^(2*n) * (1/4)^2)
    (hs : ball q ((1/100)*R) ⊆ Ω)
    (hw : ∀ y ∈ ball q ((1/100)*R), φ y ≤ U)
    (hc : ∀ y ∈ ball q ((1/100)*R), χ y = 0) :
    ‖f q‖ ≤ 1/4 := by
  have hh := h.point hχ hH hmean hR (by norm_num : 0 < (1:ℝ)/100) hs hw hc
  rw [Complex.ofReal_zero,sub_zero] at hh
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hh.trans hp) (by positivity)) (by norm_num)

end CheegerColding.ConePotential.ConePole
