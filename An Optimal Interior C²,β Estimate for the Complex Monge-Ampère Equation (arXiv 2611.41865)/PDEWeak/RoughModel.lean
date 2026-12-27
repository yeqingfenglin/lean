import PDEWeak.RoughModelApplication
import PDEWeak.RoughModelHessian

/-!
# A non-Hölder example of Theorem 1.2

The model in complex dimension two solves the signed measure equation
on the ball of radius two. The square root of its density is at least
one and has nonnegative distributional Laplacian. Theorem 1.2 applies,
although no positive Hölder exponent works for the Hessian near zero.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian
open scoped Topology ContDiff ENNReal ComplexOrder
open PshLines PshLines.FirstPass.MongeAmpere InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak.RoughModel



theorem logarithmic_example :
    HasDeterminantDensity (locally_bounded_psh (Ω := interiorBall (0:Space))
      solution_initial.1.continuousOn solution_psh) density ∧
    IntegrableOn density (ball 0 2) volume ∧
    (∀ z ∈ ball (0:Space) 2, root density z ∈ Icc (1:ℝ) 3) ∧
    Lower (0:Space) (root density) 0 ∧
    (⨍ z in ball (0:Space) 2, root density z) ≤ 3 ∧
    (∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 1 solution (ball 0 1) ∧
      c1HolderNorm solution (ball 0 1) 1 ≤ ENNReal.ofReal C) ∧
    ∀ β r : ℝ, 0 < β → 0 < r →
      (∀ G : Space → ℝ, G =ᵐ[volume.restrict (ball (0:Space) r)] density →
        holderSeminormOn G (ball (0:Space) r) β = ⊤) ∧
      (∀ G : Space → ℝ, G =ᵐ[volume.restrict (ball (0:Space) r)] (root density) →
        holderSeminormOn G (ball (0:Space) r) β = ⊤) ∧
      c2HolderNorm solution (ball (0:Space) r) β = ⊤ := by
  refine ⟨solution_measure,density_integrable,fun _ hz => root_bounds hz,
    root_lower,root_mean,model_c11,?_⟩
  intro β r hβ hr
  exact ⟨fun _ he => density_seminorm_top hβ hr he,
    fun _ he => root_seminorm_top hβ hr he,solution_c2HolderNorm_top hβ hr⟩

end PDEWeak.RoughModel
