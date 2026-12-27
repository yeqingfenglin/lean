import PDEWeak.TouchPSD
import PDEWeak.UpperTests
import PDEWeak.LowerTests

/-!
# Pointwise determinant equation at a twice differentiable point

The solution tests itself from both sides. The upper test gives a
semipositive complex Hessian, which is positive definite because the
density is positive. This makes the lower test applicable.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter TopologicalSpace
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ}
  {x : ComplexModel n}

theorem BTSolution.classical_at (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hd : ContDiffAt ℝ 2 u x)
    (hc : ContinuousAt f x) (hf : 0 < f x) :
    (complexHessian u x).PosDef ∧ (complexHessian u x).det.re = f x := by
  have hrefl : ∀ᶠ y in 𝓝 x, u y ≤ u y := Eventually.of_forall fun _ => le_rfl
  have hp := h.upper_psd_at hu hx hd rfl hrefl
  have hle := h.upper_det hn hu hx hc.lowerSemicontinuousAt hd hp rfl hrefl
  have hpd : (complexHessian u x).PosDef := by
    refine hp.posDef_iff_det_ne_zero.mpr fun hz => ?_
    rw [hz,Complex.zero_re] at hle
    exact hf.not_ge hle
  exact ⟨hpd,le_antisymm
    (h.lower_det hn hu hx hc.upperSemicontinuousAt hd hpd rfl hrefl) hle⟩

end PDEWeak
