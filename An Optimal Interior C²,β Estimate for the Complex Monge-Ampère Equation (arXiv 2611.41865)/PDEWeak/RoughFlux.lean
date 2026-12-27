import PDEWeak.RoughConvergence
import PDEWeak.RoughPiola
import InteriorCMA.Cofactor

/-!
# The distributional cofactor identity

The left side of the smooth Green formula uses first derivatives of the
input. On the right side the complex Hessian suffices.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open MeasureTheory Metric Filter Set KEBall InnerProductSpace
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
open InteriorCMA (Herm)
noncomputable section
namespace PDEWeak.Rough

variable {n : ℕ} {o : E n} {R : ℝ}
  {w q : ℕ → E n → ℝ} {U H : E n → Herm n} {v ψ : E n → ℝ}

/-- Pass the smooth Piola formula to the limit with the same potentials
on both sides. No real second derivatives of the limit occur. -/
theorem weak_linearization
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hp : ∀ j, ∀ x ∈ ball o R, (complexHessian (w j) x).PosDef)
    (hq : ∀ j, ContDiffOn ℝ 2 (q j) (ball o R))
    (hU : BoundedLimit o R (fun j => complexHessian (w j)) U)
    (hH : BoundedLimit o R (fun j => complexHessian (q j)) H)
    (hg : BoundedLimit o R (fun j => ∇ (q j)) (∇ v))
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hi : tsupport ψ ⊆ ball o R) :
    (∫ x in ball o R, ⟪dirichletCofactorOfMatrix (U x) (∇ v x), ∇ ψ x⟫) =
      -∫ x in ball o R, ψ x * ((U x).adjugate * H x).trace.re := by
  have hc : Continuous (∇ ψ) :=
    (toDual ℝ (E n)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hl : Continuous (fun z : (Herm n × E n) × E n =>
      ⟪dirichletCofactorOfMatrix z.1.1 z.1.2, z.2⟫) :=
    ((continuous_dirichletCofactorOfMatrix.comp continuous_fst.fst).clm_apply
      continuous_fst.snd).inner continuous_snd
  have hr : Continuous (fun z : ℝ × (Herm n × Herm n) =>
      z.1 * (z.2.1.adjugate * z.2.2).trace.re) :=
    continuous_fst.mul (Complex.continuous_re.comp
      ((continuous_snd.fst.matrix_adjugate.matrix_mul continuous_snd.snd).matrix_trace))
  have h₁ := (((hU.pair hg).pair (.fixed hc.continuousOn)).map hl).integral
  have h₂ := (((BoundedLimit.fixed hψ.continuous.continuousOn).pair (hU.pair hH)).map hr).integral
  refine tendsto_nhds_unique h₁ (h₂.neg.congr' ?_)
  filter_upwards with j
  simp only [dirichletCofactorOfMatrix_complexHessian]
  exact (piola_integral isOpen_ball (hw j) (hp j) (hq j) hψ hs hi).symm

/-- Each column of the limiting coefficient matrix is divergence free. -/
theorem weak_piola_column
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hp : ∀ j, ∀ x ∈ ball o R, (complexHessian (w j) x).PosDef)
    (hU : BoundedLimit o R (fun j => complexHessian (w j)) U)
    (a : E n) (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hi : tsupport ψ ⊆ ball o R) :
    (∫ x in ball o R, ⟪dirichletCofactorOfMatrix (U x) a, ∇ ψ x⟫) = 0 := by
  let l : E n →L[ℝ] ℝ := innerSL ℝ a
  have he : complexHessian (l : E n → ℝ) = fun _ => 0 :=
    funext (complexHessian_continuousLinearMap l)
  have hg : ∇ (l : E n → ℝ) = fun _ => a := by
    funext x
    apply ext_inner_right ℝ
    intro e
    rw [inner_gradient_left, l.hasFDerivAt.fderiv]
    rfl
  have h := weak_linearization (q := fun _ => l) (v := l)
    (H := complexHessian l) hw hp (fun _ => l.contDiff.contDiffOn) hU
    (.fixed (by rw [he]; exact continuousOn_const))
    (.fixed (by rw [hg]; exact continuousOn_const)) hψ hs hi
  simpa only [he,hg,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,mul_zero,integral_zero,
    neg_zero] using h

end PDEWeak.Rough
