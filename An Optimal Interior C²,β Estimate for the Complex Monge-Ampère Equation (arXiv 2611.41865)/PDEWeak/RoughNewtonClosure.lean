import PDEWeak.RoughNewtonBounded

/-!
# Stability of the weak Newton Hessian estimate

Bounded pointwise convergence on the unit ball preserves the same
essential bound on the distributional Hessian in each pair of directions.
No convergence of the Hessians themselves is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Metric Filter
open scoped Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {o : ComplexModel n} {v : ℕ → ComplexModel n → ℝ}
  {F : ComplexModel n → ℝ} {A M : ℝ}

theorem BoundedHessian.limit (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (ball o 1)))
    (hb : ∀ j, ∀ x ∈ ball o 1, |v j x| ≤ M)
    (hc : ∀ j, BoundedHessian o (v j) A)
    (ht : ∀ x ∈ ball o 1, Tendsto (fun j => v j x) atTop (𝓝 (F x))) :
    BoundedHessian o F A :=
  fun a b ha hb' => weak_entry_limit hA hM hv hb ht a b (fun j => hc j a b ha hb')

theorem BoundedHessian.scale (h : BoundedHessian o F A) (d : ℝ) :
    BoundedHessian o (fun x => d * F x) (|d| * A) := by
  intro a b ha hb
  obtain ⟨G,hG,hi,hb'⟩ := h a b ha hb
  refine ⟨fun x => d * G x,?_,hi.const_mul d,?_⟩
  · intro ψ hψ hs
    simp only [mul_assoc, integral_const_mul, hG ψ hψ hs]
  filter_upwards [hb'] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg d)

end PDEWeak.RoughNewton
