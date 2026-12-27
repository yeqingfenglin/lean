import PDEWeak.RoughMatrix
import PDEWeak.RoughLp

/-!
# Strong convergence on the full ball of radius 3/2

We use the weak complex Hessian and the fixed mollifications of the
potential on the whole ball. The cofactor equation and the weak Harnack
estimate use the same approximation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Filter Metric Set MeasureTheory InteriorCMA
open scoped Topology ContDiff ComplexOrder ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n

namespace Rough

theorem BoundedLimit.restrict {Y V : Type*} [MetricSpace Y] [MeasureSpace Y] [MetricSpace V]
    {a : Y} {r R : ℝ} {F : ℕ → Y → V} {g : Y → V}
    (h : BoundedLimit a R F g) (hr : r ≤ R) : BoundedLimit a r F g := by
  obtain ⟨S,hS,hF⟩ := h.bounded
  refine ⟨fun j => (h.cont j).mono (closedBall_subset_closedBall hr), ⟨S,hS,?_⟩,
    ae_mono (Measure.restrict_mono (ball_subset_ball hr) le_rfl) h.limit⟩
  filter_upwards [hF] with j hj y hy using hj (closedBall_subset_closedBall hr hy)

/-- All limits refer to a single representative and the same sequence.
The determinant limit is stated against the given density. -/
structure MatrixApproximation (o : X) (u f : X → ℝ) (B : ℝ) (U : X → Herm n) : Prop where
  neighborhood : WeakComplexHessian o (13/8) u U ∧
    MemLp U ⊤ (volume.restrict (ball o (13/8)))
  weak : WeakComplexHessian o (3/2) u U
  bounded : MemLp U ⊤ (volume.restrict (ball o (3/2)))
  values : ∀ᵐ z ∂volume.restrict (ball o (3/2)), (U z).PosSemidef ∧
    (U z).trace.re ≤ B ∧ (U z).det.re = f z ∧
    Tendsto (fun j => complexHessian (approx u j) z) atTop (𝓝 (U z))
  second : BoundedLimit o (3/2) (fun j => complexHessian (approx u j)) U
  hessian_Lp : ∀ p : ℝ≥0∞, p ≠ ⊤ → Tendsto (fun j => eLpNorm
    (fun z => complexHessian (approx u j) z - U z) p (volume.restrict (ball o (3/2))))
    atTop (𝓝 0)
  adjugate_Lp : ∀ p : ℝ≥0∞, p ≠ ⊤ → Tendsto (fun j => eLpNorm
    (fun z => (complexHessian (approx u j) z).adjugate - (U z).adjugate)
    p (volume.restrict (ball o (3/2)))) atTop (𝓝 0)
  det_Lp : ∀ p : ℝ≥0∞, p ≠ ⊤ → Tendsto (fun j => eLpNorm
    (fun z => (complexHessian (approx u j) z).det.re - f z) p (volume.restrict (ball o (3/2))))
    atTop (𝓝 0)
  det_L1 : Tendsto (fun j => ∫ z in ball o (3/2), |(complexHessian (approx u j) z).det.re - f z|)
    atTop (𝓝 0)
  approximation : Approximation o u f B (approx u) U (3/2)

end Rough
open Rough

/-- Strong convergence before applying the weak Harnack estimate. -/
theorem BTSolution.rough_matrix_Lp [NeZero n] (hs : BTSolution (interiorBall o) u f)
    (hu : Continuous u) (hc : ContDiffOn ℝ 1 u (ball o 2))
    (hB : 0 < B) (hΔ : LaplacianDensity o (7/4) u B) :
    ∃ U : X → Herm n, MatrixApproximation o u f B U := by
  obtain ⟨U,hw,hL,hU'⟩ := hs.rough_matrix_radius (r := 13/8)
    hu hc hB hΔ (by norm_num) (by norm_num) (by norm_num)
  have hi : ball o (3/2) ⊆ ball o (13/8) := ball_subset_ball (by norm_num)
  have hm := Measure.restrict_mono (μ := volume) hi le_rfl
  have hU := ae_mono hm hU'
  have hp (j : ℕ) (z : X) (hz : z ∈ closedBall o (3/2)) :
      (complexHessian (approx u j) z).PosSemidef ∧
      (complexHessian (approx u j) z).trace.re ≤ B := by
    have hi : z ∈ ball o (13/8) := closedBall_subset_ball (by norm_num) hz
    exact ⟨(psh_radius hs hu (by norm_num : (13:ℝ)/8 + 1/32 ≤ 2) j).2.2 z hi,
      trace_bound_radius hu hB hΔ (by norm_num : (13:ℝ)/8 + 1/32 ≤ 7/4) j hi⟩
  have h : BoundedLimit o (3/2) (fun j => complexHessian (approx u j)) U := by
    refine ⟨fun j z _ => (hessian_continuous_at (two hu j).contDiffAt).continuousWithinAt,
      ⟨closedBall 0 B,isCompact_closedBall _ _,?_⟩,?_⟩
    · filter_upwards with j z hz
      exact mem_closedBall_zero_iff.mpr (norm_of_trace (hp j z hz).1 (hp j z hz).2)
    filter_upwards [hU] with z hz using hz.2.2.2
  have hd : Continuous (fun A : Herm n => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hdlim : BoundedLimit o (3/2) (fun j z => (complexHessian (approx u j) z).det.re) f := by
    refine ⟨(h.map hd).cont, (h.map hd).bounded, ?_⟩
    filter_upwards [hU, (h.map hd).limit] with z hz ht
    rwa [← hz.2.2.1]
  refine ⟨U,⟨hw,hL⟩,(fun i k ψ hψ ht => hw i k ψ hψ (ht.trans hi)),hL.mono_measure hm,
    hU,h,h.tendsto_eLpNorm,(h.map continuous_id.matrix_adjugate).tendsto_eLpNorm,
    hdlim.tendsto_eLpNorm,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hdlim.integral_norm_sub
  refine ⟨smooth hu, fun j z hz => (hp j z hz).1,
    ?_, h, ?_⟩
  · apply BoundedLimit.uniform ((uniform_gradient_large hc).mono (closedBall_subset_ball (by norm_num)))
    · exact fun j => ((smooth hu j).continuous_fderiv (by simp)).continuousOn
    exact fun z hz => ((hc.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num) hz))).continuousAt_fderiv one_ne_zero).continuousWithinAt
  filter_upwards [hU] with z hz
  exact ⟨hz.1,hz.2.1,hz.2.2.1⟩

end PDEWeak
