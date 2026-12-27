import PDEWeak.MixedCoordinates
import PDEWeak.ViscosityTrace
import PDEWeak.Charts
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Pullback tests and local Green regularity

Transport an upper contact through the inverse affine map. Separately,
use the positive margin around the closed averaging ball to extend a
Green average to a global twice continuously differentiable function
without changing its germ at the centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric Filter Laplacian InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open scoped Topology ComplexOrder
noncomputable section
namespace PDEWeak

variable {n : ℕ}

theorem BTSolution.viscosity_laplacian {o p x : ComplexModel n} {u f : ComplexModel n → ℝ}
    (h : BTSolution (interiorBall o) u f) (hn : 0 < n) (hu : Continuous u) (hf : Continuous f)
    {M : Herm n} (hm : M.PosDef) (hm1 : M.det = 1) (A : ComplexModel n ≃L[ℝ] ComplexModel n)
    (hA : ∀ (v : ComplexModel n → ℝ) (p y : ComplexModel n), ContDiffAt ℝ 2 v (p + A y) →
      Δ (fun x => v (p + A x)) y = 4 * (M * complexHessian v (p + A y)).trace.re)
    (hx : p + A x ∈ ball o 2) {ψ : ComplexModel n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (he : ψ x = u (p + A x)) (hle : ∀ᶠ y in 𝓝 x, u (p + A y) ≤ ψ y) :
    4 * (n:ℝ) * InteriorCMA.root f (p + A x) ≤ Δ ψ x := by
  let F (z : ComplexModel n) := A.symm (z - p)
  let v := ψ ∘ F
  have hF : ContDiff ℝ 2 F := A.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ 2 v := hψ.comp hF
  have hleft (y : ComplexModel n) : F (p + A y) = y := by simp [F]
  have hright (z : ComplexModel n) : p + A (F z) = z := by simp [F]
  have hev : v (p + A x) = u (p + A x) := by
    rw [show v = ψ ∘ F from rfl, Function.comp_apply, hleft, he]
  have hlev : ∀ᶠ z in 𝓝 (p + A x), u z ≤ v z := by
    have ht : Tendsto F (𝓝 (p + A x)) (𝓝 x) := by
      simpa only [hleft] using hF.continuous.tendsto (p + A x)
    filter_upwards [ht.eventually hle] with z hz
    rw [hright] at hz
    exact hz
  have htr := h.viscosity_trace_root hn hu.continuousOn hx hf.continuousAt
    hv.contDiffAt hev hlev M hm hm1
  have hcomp : (fun y => v (p + A y)) = ψ := funext fun y => congrArg ψ (hleft y)
  have hlap := hA v p x hv.contDiffAt
  rw [hcomp] at hlap
  rw [hlap, mul_assoc]
  exact mul_le_mul_of_nonneg_left htr (by norm_num)

/-- The extension agrees on a neighborhood, for every strictly interior
closed averaging ball. No extension of the first derivative is assumed. -/
theorem local_green_two {o z : ComplexModel n} {t : ℝ} {u : ComplexModel n → ℝ}
    (hu : ContDiffOn ℝ 1 u (ball o 2)) (ht : 0 < t) (hz : closedBall z t ⊆ ball o 2) :
    ∃ v : ComplexModel n → ℝ, ContDiff ℝ 2 v ∧ green u t =ᶠ[𝓝 z] v := by
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall z t).exists_cthickening_subset_open isOpen_ball hz
  rw [cthickening_closedBall hδ.le ht.le] at hs
  let φ : ContDiffBump z := ⟨δ/2+t,δ+t,by positivity,by linarith⟩
  let w (x : ComplexModel n) := φ x * u x
  have hw : ContDiff ℝ 1 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball o 2
    · exact φ.contDiff.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
    have hx' : φ.rOut < dist x z := lt_of_not_ge (fun h => hx (hs (mem_closedBall.mpr h)))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto x).eventually
      (lt_mem_nhds hx')] with y hy
    change φ.rOut < dist y z at hy
    unfold w
    rw [φ.zero_of_le_dist hy.le,zero_mul]
  refine ⟨green w t, Regularity.green_two hw ht, ?_⟩
  filter_upwards [closedBall_mem_nhds z (half_pos hδ)] with x hx
  unfold green
  congr 1
  apply intervalIntegral.integral_congr
  intro s hst
  rw [Set.uIcc_of_le ht.le] at hst
  dsimp only [ballMean]
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq]
  congr 2
  apply MeasureTheory.setIntegral_congr_fun measurableSet_closedBall
  intro y hy
  have hxy : dist (x + s • y) x ≤ s := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hst.1]
    exact mul_le_of_le_one_right hst.1 (by simpa using hy)
  have hb : x + s • y ∈ closedBall z φ.rIn := by
    change dist (x + s • y) z ≤ δ/2 + t
    linarith [dist_triangle (x + s • y) x z,mem_closedBall.mp hx,hst.2]
  dsimp only [w]
  rw [φ.one_of_mem_closedBall hb,one_mul]

end PDEWeak
