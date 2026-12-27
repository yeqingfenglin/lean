import InteriorCMA.SpherePrimitive
import InteriorCMA.SphereFlux
import InteriorCMA.RadialFlux

/-! # Formula (2.4) on a classical chart -/
set_option autoImplicit false
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA

/-- The real Laplacian is four times the trace of the complex Hessian.
The radial derivative contributes the reciprocal of the real dimension,
and the Green average has the normalization 2/t². -/
theorem trace_identity {n : ℕ} [NeZero n] {u : ComplexModel n → ℝ}
    (hu : ContDiff ℝ 2 u) {t : ℝ} (ht : 0 < t) (z : ComplexModel n) :
    sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re :=
  trace_of_flux hu ht z (fun _ hf => flux_average hf) (laplacian_trace hu)

end InteriorCMA
