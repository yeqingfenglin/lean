import PDEWeak.RoughNewtonCutoff
import PDEWeak.RoughPoissonEnergyCore

/-!
# Differentiating a compactly supported kernel

The source need only be locally integrable. The kernel is differentiated
under the integral, first as a linear map and then in two fixed real
directions. Summing the diagonal gives the Laplacian formula.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {v p : X → ℝ}

theorem smooth_conv (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) :
    ContDiff ℝ ∞ (conv p v) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hv hp

open RoughPoisson.Energy

theorem conv_direction (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) (a : X) :
    d a (conv p v) = conv (d a p) v := by
  funext x
  have hd : HasFDerivAt (conv p v) (conv (fderiv ℝ p) v x) x :=
    hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hv (hp.of_le (by simp)) x
  have hi : Integrable (fun y => v y • fderiv ℝ p (x-y)) volume :=
    (hc.fderiv ℝ).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hv
      (contDiff_infty_iff_fderiv.mp hp).2.continuous x
  rw [d,hd.fderiv,conv,ContinuousLinearMap.integral_apply hi a]
  rfl

theorem second_scalar (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) (x a b : X) :
    Integrable (fun y => v y * fderiv ℝ (fderiv ℝ p) (x-y) a b) volume ∧
    fderiv ℝ (fderiv ℝ (conv p v)) x a b =
      ∫ y, v y * fderiv ℝ (fderiv ℝ p) (x-y) a b := by
  have h := conv_direction (compact hc b) (smooth hp b) hv a
  rw [← conv_direction hc hp hv b, d2 (smooth_conv hc hp hv) a b, d2 hp a b] at h
  have hi := (compact (compact hc b) a).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hv (smooth (smooth hp b) a).continuous x
  rw [d2 hp a b] at hi
  exact ⟨hi,congrFun h x⟩

theorem second_apply (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) (x a b : X) :
    fderiv ℝ (fderiv ℝ (conv p v)) x a b =
      ∫ y, v y * fderiv ℝ (fderiv ℝ p) (x-y) a b :=
  (second_scalar hc hp hv x a b).2

theorem second_apply_flip (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) (x a b : X) :
    fderiv ℝ (fderiv ℝ (conv p v)) x a b =
      ∫ y, fderiv ℝ (fderiv ℝ p) y a b * v (x-y) := by
  let _ : Measure.IsNegInvariant (volume : Measure X) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := X)).measurePreserving.map_eq⟩
  rw [second_apply hc hp hv,← integral_sub_left_eq_self
    (fun y => fderiv ℝ (fderiv ℝ p) y a b * v (x-y)) volume x]
  simp only [sub_sub_cancel,mul_comm]

theorem lap_conv (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hv : LocallyIntegrable v volume) :
    Δ (conv p v) = conv (Δ p) v := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, second_apply hc hp hv, conv,smul_eq_mul,Finset.mul_sum]
  refine (integral_finsetSum _ fun i _ => ?_).symm
  exact (second_scalar hc hp hv x _ _).1

end PDEWeak.RoughNewton
