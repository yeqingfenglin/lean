import PDEWeak.RoughApproximation

/-!
# Strong convergence of the Section 4 approximations

Compact containment of the ranges, together with almost everywhere
convergence, gives convergence in every finite Lebesgue exponent.
Continuous functions of the Hessians inherit the same conclusion.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace PDEWeak.Rough

open KEBall (E complexCoordinates dirichletCofactorOfMatrix continuous_dirichletCofactorOfMatrix)
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open InteriorCMA (Herm)

namespace Approximation
variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ} {B R : ℝ}
  {v : ℕ → ComplexModel n → ℝ} {U : ComplexModel n → Herm n}
local notation "ν" => volume.restrict (ball o R)
local notation "e" => complexCoordinates n

theorem gradient_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (v j) z - fderiv ℝ u z) p ν)
      atTop (𝓝 0) :=
  h.first.tendsto_eLpNorm p hp

theorem hessian_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => complexHessian (v j) z - U z) p ν)
      atTop (𝓝 0) :=
  h.second.tendsto_eLpNorm p hp

theorem transform_Lp (h : Approximation o u f B v U R)
    {V : Type*} [NormedAddCommGroup V] {g : Herm n → V} (hg : Continuous g)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => g (complexHessian (v j) z) - g (U z)) p ν)
      atTop (𝓝 0) :=
  (h.second.map hg).tendsto_eLpNorm p hp

theorem adjugate_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm
      (fun z => (complexHessian (v j) z).adjugate - (U z).adjugate) p ν) atTop (𝓝 0) :=
  h.transform_Lp continuous_id.matrix_adjugate p hp

theorem coefficient_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => dirichletCofactorOfMatrix (complexHessian (v j) z) -
      dirichletCofactorOfMatrix (U z)) p ν) atTop (𝓝 0) :=
  h.transform_Lp continuous_dirichletCofactorOfMatrix p hp

/-- The coefficients used in the smooth Piola identities include the
vanishing positive quadratic correction in real coordinates. -/
theorem strict_coefficient_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm
      (fun x : E n => dirichletCofactorOfMatrix (KEBall.complexHessian (strict v j) x) -
        dirichletCofactorOfMatrix (U (e x))) p (volume.restrict (ball ((e).symm o) R)))
      atTop (𝓝 0) :=
  (h.strict_limit.map continuous_dirichletCofactorOfMatrix).tendsto_eLpNorm p hp

theorem det_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => (complexHessian (v j) z).det.re - f z) p ν)
      atTop (𝓝 0) := by
  refine (h.transform_Lp (Complex.continuous_re.comp continuous_id.matrix_det)
    p hp).congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [h.values] with z hz
  exact congrArg (_ - ·) hz.2.2

theorem complex_det_Lp (h : Approximation o u f B v U R) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    Tendsto (fun j => eLpNorm (fun z => (complexHessian (v j) z).det - (f z : ℂ)) p ν)
      atTop (𝓝 0) := by
  refine (h.transform_Lp continuous_id.matrix_det p hp).congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [h.values] with z hz
  have he : (U z).det = (f z : ℂ) :=
    Complex.ext hz.2.2 (Complex.nonneg_iff.mp hz.1.det_nonneg).2.symm
  exact congrArg (_ - ·) he

theorem det_L1 (h : Approximation o u f B v U R) :
    Tendsto (fun j => ∫ z in ball o R, |(complexHessian (v j) z).det.re - f z|)
      atTop (𝓝 0) := by
  have hc : Continuous (fun A : Herm n => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  refine (h.second.map hc).integral_norm_sub.congr fun j => integral_congr_ae ?_
  filter_upwards [h.values] with z hz
  simp only [hz.2.2,Real.norm_eq_abs]

end Approximation
end PDEWeak.Rough
