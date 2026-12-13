import PDEWeak.Parabolic
import KEBall.DirichletBoundaryHessianCluster

/-!
# The complex Hessian in the positive-time limit

Convergence of the real second derivatives gives convergence of the
Levi matrices. Positive semidefiniteness is closed, and the limiting
equation rules out a zero determinant. No uniform ellipticity constant
is needed for this step.
-/

set_option autoImplicit false
open Filter
open scoped Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak

theorem do_hessian_limit {n : ℕ} {u : ℕ → ComplexModel n → ℝ}
    {v : ComplexModel n → ℝ} {x : ComplexModel n} {c d : ℝ}
    (hc : 0 < c) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 d))
    (hh : Tendsto (fun j => fderiv ℝ (fderiv ℝ (u j)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x)))
    (hp : ∀ j, (complexHessian (u j) x).PosDef)
    (he : ∀ j, (complexHessian (u j) x).det.re = c * Real.exp (a j)) :
    (complexHessian v x).PosDef ∧ (complexHessian v x).det.re = c * Real.exp d := by
  have hcont : Continuous (@InteriorCMA.complexPart n) := by
    apply continuous_matrix
    intro i j
    unfold InteriorCMA.complexPart
    fun_prop
  have hm : Tendsto (fun j => complexHessian (u j) x) atTop (𝓝 (complexHessian v x)) := by
    simpa only [Function.comp_def, InteriorCMA.complexPart_eq] using (hcont.tendsto _).comp hh
  have hpsd := KEBall.dirichlet_posSemidef_of_tendsto_matrix hm
    (Eventually.of_forall fun j => (hp j).posSemidef)
  have hdet : (complexHessian v x).det.re = c * Real.exp d := by
    apply tendsto_nhds_unique
      (((Complex.continuous_re.comp continuous_id.matrix_det).tendsto _).comp hm)
    exact (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ha)).congr
      (fun j => (he j).symm)
  refine ⟨hpsd.posDef_iff_det_ne_zero.mpr ?_, hdet⟩
  intro hz
  rw [hz, Complex.zero_re] at hdet
  exact (mul_pos hc (Real.exp_pos d)).ne hdet

end PDEWeak
