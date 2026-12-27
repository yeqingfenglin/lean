import PDEWeak.RoughMatrixLp
import PDEWeak.RoughPoissonLocal
import PDEWeak.RoughPoissonGreen

/-!
# Sobolev regularity and the bounded weak complex Hessian

A single upper bound on the distributional Laplacian in a slightly
larger ball gives the full matrix of weak second derivatives on the
ball of radius 3/2. The normalized errors have finite Sobolev norms for
each fixed t. No such norm is needed in the constants of weak Harnack.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density InteriorCMA.Annuli
open scoped Topology ContDiff ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
open RoughPoisson
variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ} {α K m L B : ℝ}
local notation "X" => ComplexModel n

/-- The two conclusions used immediately before the cofactor argument. -/
theorem BTSolution.sobolev_matrix [NeZero n] (hs : BTSolution (interiorBall o) u f)
    (hu : Continuous u) (hd : ContDiffOn ℝ 1 u (ball o 2))
    (hB : 0 < B) (hΔ : LaplacianDensity o (7/4) u B) :
    (∃ U, Rough.MatrixApproximation o u f B U) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → W2p o (3/2) u p ∧
        ∀ t, 0 < t → t ≤ 1/8 → W2p o (3/2) (normalized u t) p ∧
          W2p o (13/8) (normalized u t) p := by
  refine ⟨hs.rough_matrix_Lp hu hd hB hΔ,?_⟩
  intro p hp hp'
  have h (r : ℝ) (hr : 0 < r) (hr' : r < 7/4) := interior_W2p hu
    (hd.mono (ball_subset_ball (by norm_num))) hB.le hΔ hr hr' p hp hp'
  have hu' := h (3/2) (by norm_num) (by norm_num)
  have hw := h (13/8) (by norm_num) (by norm_num)
  exact ⟨hu',fun _ ht ht' => ⟨hu'.normalized hd hp ht ht',
    hw.normalized_radius le_rfl hd hp ht ht'⟩⟩

/-- The constant for the matrix bound is chosen before the solution. -/
theorem rough_sobolev_matrix (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u f : X → ℝ, Continuous u →
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      (∃ U, Rough.MatrixApproximation o u f B U) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → W2p o (3/2) u p ∧
        ∀ t, 0 < t → t ≤ 1/8 → W2p o (3/2) (normalized u t) p ∧
          W2p o (13/8) (normalized u t) p := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨B,hB,h⟩ := rough_interior_laplacian o hn hα hα1 hK hm hL M
    (by norm_num : (7:ℝ)/4 < 2)
  refine ⟨B,hB,?_⟩
  intro u f hu hs grad hf hfloor hl hav
  exact hs.sobolev_matrix hu (grad.one (alpha_positive hn hα)) hB
    (h u f hs grad hf hfloor hl hav)

end PDEWeak
