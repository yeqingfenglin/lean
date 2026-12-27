import PDEWeak.LLZGradientEnergy
import PDEWeak.LLZCalabiDef
import KEBall.BedfordTaylorSmoothMeasure
import InteriorCMA.RadialFlux

/-!
# Real Laplacian oscillation from the Calabi energy estimate

On the sixteenth ball we integrate the real derivative estimate for
the trace along radial segments. Under the complex coordinate isometry
this trace is one quarter of the Euclidean Laplacian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Metric Laplacian
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise
noncomputable section
namespace PDEWeak.Calabi
variable {n : ℕ}

theorem of_Q (hn : 0 < n)
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ M b : ℝ, 1 ≤ M → ∀ u : E n → ℝ, ContDiff ℝ ∞ u →
      (∀ x ∈ ball 0 (1/4), (complexHessian u x).PosDef ∧ (complexHessian u x).det.re = b) →
      (∀ x ∈ closedBall 0 (1/8), (complexHessian u x).trace.re ≤ M ∧
        ((complexHessian u x)⁻¹).trace.re ≤ M) →
      ∀ x ∈ closedBall 0 (1/16), Q u x ≤ C*M^4) : PDEWeak.LLZCalabi n := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C,hC,hq⟩ := h
  have hC0 := one_pos.trans_le hC
  let K := 4 + 8*(n:ℝ)*C
  have hK : 4 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,by linarith only [hK],3,?_⟩
  intro M b hM v hv hvp hvt
  let e := complexCoordinates n
  let u := v ∘ e
  have hu : ContDiff ℝ ∞ u := hv.comp e.toContinuousLinearEquiv.contDiff
  have huv : u ∘ e.symm = v := by
    funext x
    simp [u]
  have he (y : E n) : PshLines.FirstPass.MongeAmpere.complexHessian v (e y) =
      complexHessian u y := by
    have he' := BedfordTaylor.complexHessian_coordinates (hu.contDiffAt (x := y))
    rw [huv] at he'
    exact he'
  have hv2 : ContDiff ℝ 2 v := hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hΔ (y : E n) : Δ v (e y) = 4 * trG u y := by
    rw [InteriorCMA.laplacian_trace hv2,he]
    rfl
  have hΔ0 : Δ v 0 = 4 * trG u 0 := by simpa only [map_zero] using hΔ 0
  have hp (x : E n) (hx : x ∈ ball (0:E n) (1/4)) :
      (complexHessian u x).PosDef ∧ (complexHessian u x).det.re = b := by
    rw [← he]
    exact hvp _ (mem_ball_zero_iff.mpr ((e.norm_map x).trans_lt (mem_ball_zero_iff.mp hx)))
  have ht (x : E n) (hx : x ∈ closedBall (0:E n) (1/8)) :
      (complexHessian u x).trace.re ≤ M ∧ ((complexHessian u x)⁻¹).trace.re ≤ M := by
    rw [← he]
    exact hvt _ (mem_closedBall_zero_iff.mpr ((e.norm_map x).trans_le
      (mem_closedBall_zero_iff.mp hx)))
  have hQ := hq M b hM u hu hp ht
  have hM0 := one_pos.trans_le hM
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    have hy : y ∈ closedBall (0:E n) (1/16) :=
      mem_closedBall_zero_iff.mpr ((e.norm_map y).symm.trans_le (mem_closedBall_zero_iff.mp hx))
    have hg (z : E n) (hz : z ∈ closedBall (0:E n) (1/16)) :
        ‖fderiv ℝ (trG u) z‖ ≤ (2*n*C)*M^3 :=
      gradient_trace hu (hp z (closedBall_subset_ball (by norm_num) hz)).1 hC hM
        (ht z (closedBall_subset_closedBall (by norm_num) hz)).1 (hQ z hz)
    have hd : Differentiable ℝ (trG u) :=
      (contDiff_complexHessian_trace_real hu).differentiable (by simp)
    have hosc := (convex_closedBall (0:E n) (1/16)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hg (mem_closedBall_self (by norm_num)) hy
    rw [Real.norm_eq_abs,sub_zero] at hosc
    rw [hΔ,hΔ0,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),e.norm_map]
    refine (mul_le_mul_of_nonneg_left hosc (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4*(2*(n:ℝ)*C) ≤ K by unfold K; linarith) (by positivity)) (norm_nonneg _)
  have h0 : 0 < trG u 0 :=
    dirichlet_posDef_trace_re_pos (hp 0 (mem_ball_self (by norm_num))).1
  rw [hΔ0,abs_of_pos (by positivity)]
  exact mul_le_mul hK (((ht 0 (mem_closedBall_self (by norm_num))).1).trans
    (le_self_pow₀ hM (by decide : (3:ℕ) ≠ 0))) h0.le (by linarith only [hK])

end PDEWeak.Calabi
