import PDEWeak.DoInitial
import PDEWeak.DoBoundary
import PDEWeak.DoBarrier

/-!
# Smooth compatible data for the parabolic Dirichlet problems

The quadratic collar makes the determinant constant on the sphere.
Its logarithmic ratio to the prescribed coefficient fixes the initial
time derivative of the scalar lateral data.
-/

set_option autoImplicit false

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere

namespace PDEWeak

/-- Smooth initial and lateral data with first-order compatibility
and a global smooth subsolution on the time interval of interest. -/
structure DoData {n : ℕ} (b : ℝ) (w : ComplexModel n → ℝ) (φ : ℝ → ℝ) : Prop where
  hw : ContDiff ℝ ∞ w
  hpos : ∀ x ∈ closedBall (0 : ComplexModel n) 1, (complexHessian w x).PosDef
  hw0 : EqOn w 0 (sphere (0 : ComplexModel n) 1)
  hφ : ContDiff ℝ ∞ φ
  hφ0 : φ 0 = 0
  compatible : ∀ x ∈ sphere (0 : ComplexModel n) 1,
    (complexHessian w x).det.re = b * Real.exp (deriv φ 0)
  subsolution : ∃ U : ℝ → ComplexModel n → ℝ, ContDiff ℝ ∞ (Function.uncurry U) ∧
    (∀ x ∈ closedBall (0 : ComplexModel n) 1, U 0 x ≤ w x) ∧
    (∀ t : ℝ, ∀ x ∈ sphere (0 : ComplexModel n) 1, U t x = φ t) ∧
    (∀ t ∈ Icc 0 (1/2 : ℝ), ∀ x : ComplexModel n, (complexHessian (U t) x).PosDef ∧
      ∃ d, HasDerivAt (fun s => U s x) d t ∧
        ((1-t)^n * b) * Real.exp d ≤ (complexHessian (U t) x).det.re)

/-- Approximate continuous initial data and the zero lateral data uniformly.
On every interval bounded away from zero the lateral data eventually vanish. -/
theorem do_compatible_data {n : ℕ} (hn : 0 < n) {v : ComplexModel n → ℝ}
    (hv : Continuous v) (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v)
    (hz : EqOn v 0 (sphere (0 : ComplexModel n) 1)) {b : ℝ} (hb : 0 < b) :
    ∃ (w : ℕ → ComplexModel n → ℝ) (φ : ℕ → ℝ → ℝ),
      (∀ j, DoData b (w j) (φ j)) ∧
      TendstoUniformlyOn w v atTop (closedBall (0 : ComplexModel n) 1) ∧
      TendstoUniformlyOn φ 0 atTop (Icc 0 (1/2 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, EqOn (φ j) 0 (Ici δ)) := by
  obtain ⟨w,hw,hpos,hw0,hdet,hlim⟩ := do_initial_approx_zero hv hp hz
  choose A hA he using hdet
  obtain ⟨φ,hφ,hφ0,hd,hlimφ,hoff⟩ := do_boundary_approx (fun j => Real.log (A j / b))
  refine ⟨w,φ,?_,hlim,hlimφ,hoff⟩
  intro j
  refine ⟨hw j,hpos j,hw0 j,hφ j,hφ0 j,?_,
    do_subsolution hn (hw j) (hw0 j) (hφ j) (hφ0 j) b⟩
  intro x hx
  rw [he j x hx, (hd j).deriv, Real.exp_log (div_pos (hA j) hb), mul_div_cancel₀ _ hb.ne']

end PDEWeak
