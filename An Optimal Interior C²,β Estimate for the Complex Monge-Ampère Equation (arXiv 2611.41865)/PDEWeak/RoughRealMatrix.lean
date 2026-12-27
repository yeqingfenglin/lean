import PDEWeak.RoughEstimate
import PDEWeak.RoughNewtonMatrix

/-!
# A single bounded real Hessian matrix on the unit ball

Each fixed real orthonormal basis gives simultaneous representatives
of all second derivatives of the original potential. Symmetry and
the entrywise bound hold on the same set of full measure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.Elementwise
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {α K m L U : ℝ}
local notation "X" => ComplexModel n
local notation "I" => Fin (2*n)

/-- The uniform bound is chosen independently of the solution, its
density and the real orthonormal basis. -/
theorem rough_real_matrix (o : X) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u f : X → ℝ, BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      ∀ b : OrthonormalBasis I ℝ X, ∃ H : X → Matrix I I ℝ,
      (∀ i j, RoughPoisson.Entry o 1 u (b i) (b j) (fun x => H x i j)) ∧
      MemLp H ⊤ (volume.restrict (ball o 1)) ∧
      ∀ᵐ x ∂volume.restrict (ball o 1), (H x).IsSymm ∧ ‖H x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := rough_real_hessian o hn hα hα1 hK hm hL hU M
  refine ⟨C,hC,?_⟩
  intro u f hs hb grad hf hfloor hl hav b
  exact (h u f hs hb grad hf hfloor hl hav).matrix hC b

end PDEWeak
