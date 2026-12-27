import InteriorCMA.Comparison
import InteriorCMA.TraceExtension
import InteriorCMA.TraceIdentity

/-!
# Reduction to the two complex Monge–Ampère inputs

The scalar identity follows from local C¹ regularity. Both remaining
conditions hold for classical solutions, and we prove a sufficient
approximation criterion that requires no control of second derivatives
other than positivity and determinant bounds.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set Filter MeasureTheory
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace InteriorCMA

variable {n : ℕ} {o z : ComplexModel n} {u g : ComplexModel n → ℝ} {α K t : ℝ}

theorem GradientBound.trace_identity [NeZero n] (h : GradientBound u (ball o 2) α K)
    (hα : 0 < α) (ht : 0 < t) (ht1 : t ≤ 1/2) (hz : z ∈ closedBall o 1) :
    sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re :=
  Regularity.trace_local (fun _ hp _ hs x => InteriorCMA.trace_identity hp hs x)
    (h.one hα) ht ht1 hz

structure ChartInput (o : ComplexModel n) (u g : ComplexModel n → ℝ) : Prop where
  comparison : StrictComparison o u (fun z => g z ^ n)
  mixed : ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o 1, ∀ M : Herm n,
    M.PosDef → M.det = 1 → (n:ℝ) * green g t z ≤ (M * averageHessian u t z).trace.re

theorem ChartInput.toAnalyticInput [NeZero n] (hin : ChartInput o u g)
    (grad : GradientBound u (ball o 2) α K) (hα : 0 < α) : AnalyticInput o u g :=
  ⟨hin.comparison,hin.mixed,fun _ ht h1 _ hz => grad.trace_identity hα ht h1 hz⟩

theorem ChartInput.classical (hn : 0 < n) (hu : ContDiff ℝ 2 u) (hg : Continuous g)
    (he : ∀ z ∈ ball o 2, (complexHessian u z).PosSemidef ∧ 0 ≤ g z ∧
      (complexHessian u z).det.re = g z ^ n) : ChartInput o u g := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := AnalyticInput.classical hn hu hg he (fun _ ht _ z _ => trace_identity hu ht z)
  exact ⟨h.comparison,h.mixed⟩

theorem ChartInput.of_classical_uniform {w : ComplexModel n → ℝ}
    {v f : ℕ → ComplexModel n → ℝ} {r : ℕ → ℝ} {B : ℝ} (hn : 0 < n)
    (hu : ContDiff ℝ 1 w) (hw : EqOn u w (closedBall o (7/4)))
    (hv : ∀ j, ContDiff ℝ 2 (v j))
    (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ j, 0 ≤ r j)
    (hb : ∀ j z, ‖fderiv ℝ (v j) z - fderiv ℝ w z‖ ≤ r j)
    (hf : ∀ j, Continuous (f j))
    (hlim : ∀ᵐ y ∂volume.restrict (ball o 2), Tendsto (fun j => f j y) atTop (𝓝 (g y)))
    (he : ∀ j, ∀ y ∈ ball o 2, (complexHessian (v j) y).PosSemidef ∧
      0 ≤ f j y ∧ f j y ≤ B ∧ f j y ^ n ≤ (complexHessian (v j) y).det.re)
    (hval : TendstoUniformlyOn v u atTop (ball o 1))
    (hdet : TendstoUniformlyOn (fun j y => (complexHessian (v j) y).det.re)
      (fun y => g y ^ n) atTop (ball o 1)) :
    ChartInput o u g := by
  refine ⟨StrictComparison.of_classical_uniform (fun j _ _ => (hv j).contDiffAt) hval hdet,?_⟩
  intro t ht ht1 z hz M hm hm1
  have hc' := green_congr_local hw ht ht1 hz
  have hd : fderiv ℝ (fderiv ℝ (green u t)) z = fderiv ℝ (fderiv ℝ (green w t)) z :=
    hc'.fderiv.fderiv_eq
  have heq : averageHessian u t z = averageHessian w t z := by
    unfold averageHessian
    rw [← complexPart_eq,← complexPart_eq,hd]
  rw [heq]
  exact mixed_of_approximation hn hu hv hr hr0 hb hf hlim he ht ht1 hz M hm hm1

/-- The normalization of the rescaled potential cancels the two factors
from differentiating the affine map. -/
theorem complexHessian_zoom (hu : ContDiff ℝ 2 u) {a : ℝ} (ha : 0 < a)
    (p x : ComplexModel n) :
    complexHessian (zoom p a u) x = complexHessian u (p+a • x) := by
  have hd : fderiv ℝ (zoom p a u) =
      a⁻¹ • (fun y => fderiv ℝ u (p+a • y)) := by
    funext y
    exact (zoom_derivative ha (hu.differentiable (by norm_num) _)).2
  have hsm : fderiv ℝ (fderiv ℝ (zoom p a u)) x =
      a⁻¹ • fderiv ℝ (fun y => fderiv ℝ u (p+a • y)) x := by
    rw [hd]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fun y => fderiv ℝ u (p+a • y)) a⁻¹) x
  rw [← complexPart_eq,← complexPart_eq,hsm,
    fderiv_comp_smul (f := fun z => fderiv ℝ u (p+z)),fderiv_comp_add_left,
    smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

/-- A single classical determinant equation supplies the chart inputs
simultaneously at all admissible centres and scales. -/
theorem ChartInput.classical_zoom (hn : 0 < n) (hu : ContDiff ℝ 2 u) (hg : Continuous g)
    (he : ∀ z ∈ ball o 2, (complexHessian u z).PosSemidef ∧ 0 ≤ g z ∧
      (complexHessian u z).det.re = g z ^ n)
    {a : ℝ} (ha : 0 < a) {p : ComplexModel n} (hp : p ∈ ball o (2-2*a)) :
    ChartInput 0 (zoom p a u) (pull p a g) := by
  apply ChartInput.classical hn (by unfold zoom; fun_prop) (by unfold pull; fun_prop)
  intro y hy
  rw [complexHessian_zoom hu ha]
  exact he _ (chart_inside hp (zoom_mem p ha hy))

end InteriorCMA
