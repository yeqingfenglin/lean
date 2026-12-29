import CheegerColding.HarmonicFrame
import CheegerColding.MixedHessian

/-!
# Derivatives of coordinate maps and polynomially weighted test functions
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

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem derivative_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → E} {φ : E → ℝ} (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,E) ∞ F)
    (hφ : ContDiff ℝ ∞ φ) (v : TangentSpace (𝓡 (m+1)) x) :
    mvfderiv (𝓡 (m+1)) (φ ∘ F) x v = fderiv ℝ φ (F x) (mvfderiv (𝓡 (m+1)) F x v) := by
  rw [mvfderiv_comp x (hφ.differentiable (by simp) (F x)).mdifferentiableAt
    ((hF x).mdifferentiableAt (by simp))]
  simp only [mvfderiv,mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply]
  rfl

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem project_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → E} (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,E) ∞ F)
    (P : E →L[ℝ] ℝ) (v : TangentSpace (𝓡 (m+1)) x) :
    P (mvfderiv (𝓡 (m+1)) F x v) = mvfderiv (𝓡 (m+1)) (P ∘ F) x v := by
  rw [derivative_comp hF P.contDiff,P.hasFDerivAt.fderiv]

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem valueVector_smooth (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) :
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ,Fin j → ℝ) ∞ (valueVector u) :=
  contMDiff_pi_space.mpr hu

theorem derivative_valueVector (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) (x : X) (i : Fin j) :
    mvfderiv (𝓡 (m+1)) (valueVector u) x (D.gradient (u i) x) =
      fun l => gramField D u x l i := by
  funext l
  let P : (Fin j → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj l
  exact (project_derivative (valueVector_smooth hu) P (D.gradient (u i) x)).trans
    (D.inner_gradient (u l) x (D.gradient (u i) x)).symm

def weightedCoefficient (D : LeviCivitaData g) (u : Fin j → X → ℝ) (χ : X → ℝ)
    (v : Fin j → ℝ) (i : Fin j) (x : X) :=
  χ x * gramCoefficient i (gramField D u x,v)

def weightedDensity (D : LeviCivitaData g) (u : Fin j → X → ℝ) (χ : X → ℝ) (x : X) :=
  χ x * gramWeight (gramField D u x)

theorem weighted_chain (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    {ψ : (Fin j → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (χ : X → ℝ) (v : Fin j → ℝ) (x : X) :
    (∑ i, weightedCoefficient D u χ v i x *
      mvfderiv (𝓡 (m+1)) (ψ ∘ valueVector u) x (D.gradient (u i) x)) =
    weightedDensity D u χ x * fderiv ℝ ψ (valueVector u x) v := by
  have he := congrArg (fderiv ℝ ψ (valueVector u x)) (weighted_cramer (gramField D u x) v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [weightedCoefficient,weightedDensity,derivative_comp (valueVector_smooth hu) hψ,
    derivative_valueVector D hu,mul_assoc,← Finset.mul_sum,he]

end CheegerColding