import PDEWeak.Rescaling
import PDEWeak.SmoothTests
import InteriorCMA.OriginalData

/-! # Chart inputs from the Bedford–Taylor equation

This module proves comparison and reduces the second chart condition
to a mixed trace inequality on physical balls. MixedContinuous supplies
that inequality for continuous densities.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Metric Set MeasureTheory TopologicalSpace
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f g : ComplexModel n → ℝ}
  {o p : ComplexModel n} {a m L : ℝ}

theorem BTSolution.strictComparison (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (ho : ball o 1 ⊆ Ω)
    (hf : ∀ x ∈ ball o 1, UpperSemicontinuousAt f x) : StrictComparison o u f :=
  (h.smoothComparison hn hu ho).strict (hu.mono ho) hf

/-- The representative only has to agree with the density almost everywhere
in the original coordinates. -/
theorem BTSolution.strict_chart (h : BTSolution (interiorBall o) u f) (hn : 0 < n)
    (hu : ContinuousOn u (ball o 2))
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), g z ^ n = f z)
    (hg : ∀ z ∈ ball o 2, UpperSemicontinuousAt (fun y => g y ^ n) z)
    (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) :
    StrictComparison 0 (zoom p a u) (fun z => pull p a g z ^ n) := by
  have hi : MapsTo (fun y => p + a • y) (ball (0 : ComplexModel n) 1) (ball o 2) :=
    fun _ hz => chart_inside hp (zoom_mem p ha
      (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz))
  have hc : Continuous (fun y : ComplexModel n => p + a • y) := by fun_prop
  have h' : BTSolution (interiorBall o) u (fun z => g z ^ n) := h.congr_ae
    (Filter.EventuallyEq.symm he)
  apply (h'.smooth_chart hn hu ha hp).strict
  · exact continuousOn_const.mul (hu.comp hc.continuousOn hi)
  · intro z hz b hb
    exact (hc.tendsto z).eventually (hg _ (hi hz) b hb)

/-- A single local mixed trace estimate on physical balls in B₂. -/
def MixedEstimate (o : ComplexModel n) (u g : ComplexModel n → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ z, closedBall z t ⊆ ball o 2 → ∀ M : Herm n,
    M.PosDef → M.det = 1 → (n:ℝ) * green g t z ≤ (M * averageHessian u t z).trace.re

/-- This identity also holds for the total Fréchet derivative used by Lean.
Invertible affine changes of variables preserve differentiability and
non-differentiability alike. -/
theorem hessian_zoom (u : ComplexModel n → ℝ) (ha : 0 < a) (p x : ComplexModel n) :
    complexHessian (zoom p a u) x = complexHessian u (p + a • x) := by
  have hd : fderiv ℝ (zoom p a u) = a⁻¹ • (fun y => fderiv ℝ u (p + a • y)) := by
    change fderiv ℝ ((a^2)⁻¹ • (fun y => u (p+a • y))) = _
    rw [fderiv_const_smul_field]
    funext y
    simp only [Pi.smul_apply]
    rw [fderiv_comp_smul (f := fun z => u (p+z)), fderiv_comp_add_left,
      smul_smul, show (a^2)⁻¹ * a = a⁻¹ by field_simp]
  have hsm : fderiv ℝ (fderiv ℝ (zoom p a u)) x =
      a⁻¹ • fderiv ℝ (fun y => fderiv ℝ u (p+a • y)) x := by
    rw [hd]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fun y => fderiv ℝ u (p+a • y)) a⁻¹) x
  rw [← complexPart_eq, ← complexPart_eq, hsm,
    fderiv_comp_smul (f := fun z => fderiv ℝ u (p+z)), fderiv_comp_add_left,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

theorem averageHessian_zoom (u : ComplexModel n → ℝ) (ha : 0 < a)
    (p z : ComplexModel n) (t : ℝ) :
    averageHessian (zoom p a u) t z = averageHessian u (a*t) (p+a • z) := by
  have he : green (zoom p a u) t = zoom p a (green u (a*t)) := by
    funext x
    exact green_zoom u p x ha t
  unfold averageHessian
  rw [he, hessian_zoom _ ha]

theorem BTSolution.chart (h : BTSolution (interiorBall o) u f) (hn : 0 < n)
    (hu : ContinuousOn u (ball o 2))
    (he : ∀ᵐ z ∂volume.restrict (ball o 2), g z ^ n = f z)
    (hg : ∀ z ∈ ball o 2, UpperSemicontinuousAt (fun y => g y ^ n) z)
    (hmix : MixedEstimate o u g) (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) :
    ChartInput 0 (zoom p a u) (pull p a g) := by
  refine ⟨h.strict_chart hn hu he hg ha hp, ?_⟩
  intro t ht ht1 z hz M hM hdet
  rw [green_pull _ _ _ ha, averageHessian_zoom _ ha]
  apply hmix _ (mul_pos ha ht) _ _ M hM hdet
  intro y hy
  apply chart_inside hp
  have hz' : dist (p + a • z) p ≤ a := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le (by simpa using hz)
  rw [mem_ball]
  linarith [mem_closedBall.mp hy, dist_triangle y (p + a • z) p,
    mul_le_mul_of_nonneg_left ht1 ha.le]

end PDEWeak
