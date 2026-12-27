import PDEWeak.RoughMatrix

/-!
# A bounded complex Hessian for the weak equation

The hypothesis on the real Laplacian is purely distributional. The
approximants have bounded positive semidefinite complex Hessians and
their first derivatives converge uniformly on the smaller ball.
The limiting matrix has the prescribed determinant almost everywhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace PshLines InteriorCMA
open scoped Topology ContDiff ComplexOrder Convolution ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak
open Rough
variable {n : ℕ} {o x : ComplexModel n} {u f : ComplexModel n → ℝ} {B : ℝ}
local notation "X" => ComplexModel n

/-- The same approximating potentials can be used to pass to the limit in
the cofactor identity and in the first derivatives of the test potential. -/
theorem BTSolution.rough_hessian [NeZero n] (hs : BTSolution (interiorBall o) u f) (hu : Continuous u)
    (hc : ContDiffOn ℝ 1 u (ball o 2)) (hB : 0 < B) (hΔ : LaplacianDensity o (3/2) u B) :
    ∃ (v : ℕ → X → ℝ) (U : X → Herm n),
      (∀ j, ContDiff ℝ ∞ (v j)) ∧
      (∀ j, ∀ x ∈ ball o (11/8), (complexHessian (v j) x).PosSemidef ∧
        (complexHessian (v j) x).trace.re ≤ B) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (v j)) (fderiv ℝ u) atTop (ball o (11/8)) ∧
      (∀ᵐ x ∂volume.restrict (ball o (11/8)),
        Tendsto (fun j => complexHessian (v j) x) atTop (𝓝 (U x)) ∧
        (U x).PosSemidef ∧ (U x).trace.re ≤ B ∧ (U x).det.re = f x) := by
  have hp (j : ℕ) (y : X) (hy : y ∈ ball o (11/8)) :=
    pos_trace hs hu hB hΔ j (ball_subset_ball (by norm_num) hy)
  obtain ⟨U,_,_,hU⟩ := hs.rough_matrix_radius (r := 11/8)
    hu hc hB hΔ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨approx u,U,smooth hu,hp,uniform_gradient hc,?_⟩
  filter_upwards [hU] with y hy
  exact ⟨hy.2.2.2,hy.1,hy.2.1,hy.2.2.1⟩

end PDEWeak
