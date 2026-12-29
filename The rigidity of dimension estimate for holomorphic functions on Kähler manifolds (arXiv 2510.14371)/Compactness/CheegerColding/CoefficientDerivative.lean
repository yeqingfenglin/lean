import CheegerColding.GramDerivative

/-!
# Smoothness and first derivative estimates for the coefficients in Cramer's rule
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped InnerProductSpace

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {j : ℕ} {x : X} {u : Fin j → X → ℝ} {L : ℝ}
  {χ : X → ℝ} {R C : ℝ} {v : Fin j → ℝ}

theorem weightedCoefficient_smooth (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ) (v : Fin j → ℝ) (i : Fin j) :
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (weightedCoefficient D u χ v i) :=
  hχ.mul ((gramCoefficient_smooth i).contMDiff.comp
    ((gramField_smooth D hu).prodMk_space contMDiff_const))

theorem weightedDensity_smooth (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ) :
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (weightedDensity D u χ) :=
  hχ.mul ((gramWeight_smooth j).contMDiff.comp (gramField_smooth D hu))

theorem coefficient_derivative_bound (D : LeviCivitaData g) (hL : 0 ≤ L) (hC : GramBounds j L C)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hl : ∀ i, g.tangentNorm x (D.gradient (u i) x) ≤ L)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ χ) (hq : χ x ∈ Icc 0 1)
    (hg : g.tangentNorm x (D.gradient χ x) ≤ R) (hv : ‖v‖ ≤ 1) (i : Fin j) :
    |mvfderiv (𝓡 (m+1)) (weightedCoefficient D u χ v i) x (D.gradient (u i) x)| ≤
      C * (2 * L^2) * (1 + frameHessian D u x) + C * (R * L) := by
  let F (y : X) := (gramField D u y,v)
  let f := gramCoefficient i ∘ F
  have hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,GramArray j × (Fin j → ℝ)) ∞ F :=
    (gramField_smooth D hu).prodMk_space contMDiff_const
  have hf : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ f := (gramCoefficient_smooth i).contMDiff.comp hF
  have hG := gramField_bound D hL hl
  have hc := hC.pos
  change |mvfderiv (𝓡 (m+1)) (fun y => χ y * f y) x (D.gradient (u i) x)| ≤ _
  rw [mvfderiv_fun_mul ((hχ x).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hq.1]
  apply add_le_add
  · apply (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans
    unfold f
    rw [derivative_comp hF (gramCoefficient_smooth i),← Real.norm_eq_abs,mul_assoc C]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    exact mul_le_mul (hC.deriv _ hG v hv i) (derivative_gram_bound D hL hu hl i v)
      (norm_nonneg _) hc.le
  · apply mul_le_mul (hC.coeff _ hG v hv i) _ (abs_nonneg _) hc.le
    exact (D.abs_mvfderiv_le_gradient_norm _ _ _).trans
      (mul_le_mul hg (hl i) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hg))

end CheegerColding