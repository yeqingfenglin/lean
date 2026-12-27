import PDEWeak.RoughGreen
import PDEWeak.RoughContactLaplacian
import PDEWeak.RoughContactSup
import PDEWeak.RoughWeakUncorrected
import PDEWeak.RoughRealMatrix
import PDEWeak.RoughNewtonAnnulus
import PDEWeak.RoughTheorem
import PDEWeak.RoughSobolev
import PDEWeak.RoughLp
import PDEWeak.RoughPoissonLocal
import PDEWeak.RoughPoissonGreen

/-!
# Local real second derivatives for the rough equation

Rescale Theorem 1.2 on interior balls and use the resulting local
Lipschitz bounds. The local Poisson argument before linearization gives
all finite exponents. The final estimate gives the additional endpoint
p = ∞ and identifies the classical real Hessian almost everywhere.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open MeasureTheory Metric Set
open scoped ENNReal NNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ}
  {α K m L U : ℝ}
local notation "X" => ComplexModel n

/-- Theorem 1.2 on arbitrary sufficiently small subballs. A finite bound
for the potential follows from its gradient regularity on each chart. -/
theorem BTSolution.rough_local (hs : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) :
    ∀ x ∈ ball o 2, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ball x r ⊆ ball o 2 ∧
      GradientBound u (ball x r) 1 C := by
  apply Rough.local_gradient hK hL hs grad hf hfloor hl
  intro v g k l hk hl' hv hd hg hm' hlow
  obtain ⟨w,hw,he⟩ := potential_extension (alpha_positive hn hα) hk hd
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X) 2).exists_bound_of_continuousOn hw.continuousOn
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  have hvb (z : X) (hz : z ∈ ball (0:X) 2) : |v z| ≤ B := by
    rw [he hz,← Real.norm_eq_abs]
    exact hB z (ball_subset_closedBall hz)
  obtain ⟨C,hC,h⟩ := interior_c11_rough 0 hn hα hα1 hk hm hl' hb
    (⨍ z in ball (0:X) 2, root g z)
  exact ⟨C,hC,(h v g hv hvb hd hg hm' hlow le_rfl).2⟩

/-- Local Sobolev regularity with the actual derivatives after obtaining
the Lipschitz estimate on each smaller chart. -/
theorem BTSolution.rough_local_sobolev (hs : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (p : ℝ≥0∞) :
    RoughSobolev.LocalW2p (ball o 2) u p := by
  apply rough_sobolev isOpen_ball _ p
  intro x hx
  obtain ⟨r,C,hr,hC,_,hg⟩ := hs.rough_local hn hα hα1 hK hm hL grad hf hfloor hl x hx
  exact ⟨r,C,hr,hC.le,hg⟩

/-- An endpoint strengthening after Theorem 1.2. The Hessian represents
the distributional derivatives in all pairs of real directions. -/
theorem interior_rough_sobolev (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hm : 0 < m) (hL : 0 ≤ L) (hs : BTSolution (interiorBall o) u f)
    (hu : ContDiffOn ℝ 1 u (ball o 2)) (hsize : c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U)
    (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (p : ℝ≥0∞) : RoughSobolev.LocalW2p (ball o 2) u p := by
  have grad := (Rough.from_norm (alpha_positive hn hα) hU hu hsize).2
  exact hs.rough_local_sobolev hn hα hα1 (by positivity) hm hL grad hf hfloor hl p

end PDEWeak
