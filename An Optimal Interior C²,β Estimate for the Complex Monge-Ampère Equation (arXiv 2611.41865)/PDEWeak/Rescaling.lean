import PDEWeak.BedfordTaylor
import InteriorCMA.FinalCharts

/-! # Comparison in translated and rescaled coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set TopologicalSpace
open scoped ContDiff ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open InteriorCMA
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f : ComplexModel n → ℝ}
  {o p : ComplexModel n} {a : ℝ}

/-- Compare on the physical ball, pulling the smooth test back by the
inverse affine map. No regularity of the Hessian of u is used. -/
theorem BTSolution.smooth_zoom (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (ha : 0 < a)
    (hp : ∀ z ∈ ball (0 : ComplexModel n) 1, p + a • z ∈ Ω) :
    SmoothComparison 0 (zoom p a u) (pull p a f) := by
  intro x r hr hsub ψ hc hd hb
  let F (y : ComplexModel n) := -(a⁻¹ • p) + a⁻¹ • y
  let q := zoom (-(a⁻¹ • p)) a⁻¹ ψ
  have hq : ContDiff ℝ ∞ q := by unfold q zoom; fun_prop
  have hF (y : ComplexModel n) : p + a • F y = y := by
    unfold F
    rw [smul_add, smul_neg, smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne']
    abel
  have hFx : F (p + a • x) = x := by
    unfold F
    rw [smul_add, inv_smul_smul₀ ha.ne']
    abel
  have hdist (y : ComplexModel n) :
      dist y (p + a • x) = a * dist (F y) x := by
    conv => lhs; arg 1; rw [← hF y]
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le]
  have hcl {y : ComplexModel n} (hy : y ∈ closedBall (p+a • x) (a*r)) :
      F y ∈ closedBall x r := by
    rw [mem_closedBall, hdist] at hy
    exact mem_closedBall.mpr (le_of_mul_le_mul_left hy ha)
  have hΩ : closedBall (p+a • x) (a*r) ⊆ Ω := by
    intro y hy
    exact hF y ▸ hp (F y) (hsub (hcl hy))
  have hH (y : ComplexModel n) : complexHessian q y = complexHessian ψ (F y) :=
    complexHessian_zoom (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (inv_pos.mpr ha) _ _
  have hineq (y : ComplexModel n) : q y ≤ u y ↔ ψ (F y) ≤ zoom p a u (F y) := by
    change (a⁻¹ ^ 2)⁻¹ * ψ (F y) ≤ u y ↔ ψ (F y) ≤ (a^2)⁻¹ * u (p + a • F y)
    rw [hF, inv_pow, inv_inv, le_inv_mul_iff₀ (by positivity : 0 < a^2)]
  have hle : q (p+a • x) ≤ u (p+a • x) := by
    refine h.compare_ball hn hu hΩ hq ?_ ?_ ?_ _ (mem_ball_self (mul_pos ha hr))
    · intro y hy
      rw [hH]
      exact (hd _ (hcl (ball_subset_closedBall hy))).1.posSemidef
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_ball] with y hy
      have hj : f (p+a • F y) < (complexHessian ψ (F y)).det.re :=
        (hd _ (hcl (ball_subset_closedBall hy))).2
      rw [hH]
      rw [hF] at hj
      exact hj.le
    · intro y hy
      rw [mem_sphere, hdist] at hy
      exact (hineq y).mpr (hb _ (mem_sphere.mpr (mul_left_cancel₀ ha.ne' hy)))
  simpa only [hFx] using (hineq _).mp hle

/-- Physical domain for the two interior estimates. -/
def interiorBall (o : ComplexModel n) : Opens (ComplexModel n) := ⟨ball o 2, isOpen_ball⟩

theorem BTSolution.smooth_chart (h : BTSolution (interiorBall o) u f) (hn : 0 < n)
    (hu : ContinuousOn u (ball o 2)) (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) :
    SmoothComparison 0 (zoom p a u) (pull p a f) :=
  h.smooth_zoom hn hu ha (fun _ hz => chart_inside hp (zoom_mem p ha
    (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)))

end PDEWeak
