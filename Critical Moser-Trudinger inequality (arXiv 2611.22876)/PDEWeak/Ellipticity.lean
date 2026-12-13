import PDEWeak.Classification
import KEBall.DirichletClosedBallEllipticity
import KEBall.BoundaryRegularity

/-! # Uniform positivity on the closed ball in Propositions 3.3 and 3.4

The real metric form is the realification of the complex Hessian in
KE-ball coordinates. Compactness is used after extending positivity
from the interior to the sphere.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open InnerProductSpace Metric Set
open scoped ComplexOrder ContDiff
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {Λ : ℝ}

theorem uniform_metric_bound (hn : 0 < n) {v : E n → ℝ} (h : MeanField.Solution Λ v) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall n, ∀ w : E n,
      l * ‖w‖ ^ 2 ≤ realMetricForm v x w w := by
  let R := InnerProductSpace.toDual ℝ (E n)
  let A (x : E n) : E n →L[ℝ] E n :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (hermitianRealification (complexHessian v x))
  have he (x w : E n) :
      inner ℝ (A x w) w = hermitianRealification (complexHessian v x) w w := by
    exact congrArg (fun F : E n →L[ℝ] ℝ => F w)
      (R.apply_symm_apply (hermitianRealification (complexHessian v x) w))
  have hc : ContinuousOn A (closedUnitBall n) := by
    obtain ⟨U,hU,hsub,hs⟩ := h.2.2.1
    have hR := (ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n)
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    exact (hR.comp_continuousOn (hermitianRealification_contDiffOn
      (complexHessian_contDiffOn hU hs)).continuousOn).mono hsub
  have hp (x) (hx : x ∈ closedUnitBall n) (w : E n) (hw : w ≠ 0) :
      0 < inner ℝ (A x w) w := by
    rw [he]
    exact hermitianRealification_pos (h.2.hessian_posDef_closedBall hx) w hw
  obtain ⟨l,_,hl,_,_,hbound⟩ := exists_uniform_ellipticity_of_continuous_closedBall_operator hn hc hp
  refine ⟨l,hl,fun x hx w => ?_⟩
  rw [realMetricForm_eq, ← he]
  exact hbound x hx w

/-- The smoothing assumption is the only flow theorem used here. -/
theorem weak_uniform_positivity (hn : 0 < n) (flow : ShortTimeSmoothing n)
    {u : ComplexModel n → EReal} (h : Weak.Solution Λ u) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧ EqOn u (realModelPotential v) (complexUnitBall n) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall n, ∀ w : E n,
        l * ‖w‖ ^ 2 ≤ realMetricForm v x w w := by
  obtain ⟨v,hv,he⟩ := weak_smooth_representative hn flow h
  exact ⟨v,hv,he,uniform_metric_bound hn hv⟩

end PDEWeak
