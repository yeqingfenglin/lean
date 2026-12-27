import PDEWeak.RoughLaplacian
import PDEWeak.RoughPoissonSpace

/-!
# Interior Sobolev regularity before the real Hessian estimate

The estimates for the distributional Laplacian are available on every
strictly smaller ball. Apply the local Poisson result there, using
continuous extensions only to evaluate ambient integrals. The equation
and the weak derivatives depend only on the original open ball.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o a b : ComplexModel n} {u v f F : ComplexModel n → ℝ}
  {α K m L r R B : ℝ} {p : ℝ≥0∞}
local notation "X" => ComplexModel n

namespace RoughPoisson

theorem Entry.congr (h : Entry o r v a b F) (he : EqOn u v (ball o r)) :
    Entry o r u a b F := by
  intro φ hφ ht
  rw [h φ hφ ht]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball o r
  · rw [he hx]
  have hnt : x ∉ tsupport (fun y => fderiv ℝ (fderiv ℝ φ) y a b) :=
    fun h => hx (ht (support_second φ a b h))
  have hf := image_eq_zero_of_notMem_tsupport hnt
  change fderiv ℝ (fderiv ℝ φ) x a b = 0 at hf
  rw [hf,mul_zero,mul_zero]

/-- A version using only C¹ regularity of the given potential on the
original ball. No behavior outside that ball is assumed. -/
theorem W2p_of_laplacian [NeZero n] (hd : ContDiffOn ℝ 1 u (ball o 2))
    (hv : Continuous v) (he : EqOn u v (ball o 2))
    (hB : 0 ≤ B) (hΔ : LaplacianDensity o R u B)
    (hr : 0 < r) (hlt : r < R) (hR : R < 2)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) : W2p o r u p := by
  have hΔ' := laplacian_congr_ball hΔ he.symm hR
  have hv' := hessianLp_of_laplacian hv hB hΔ' hr hlt p hp hp'
  apply HessianLp.sobolev _ (fun _ hx => hd.contDiffAt
    (isOpen_ball.mem_nhds (closedBall_subset_ball (hlt.trans hR) hx)))
  intro a b
  obtain ⟨F,hF,hE⟩ := hv' a b
  exact ⟨F,hF,hE.congr (he.mono (ball_subset_ball (hlt.trans hR).le))⟩

end RoughPoisson

/-- The interior Sobolev proposition in Section 4. Every compact subset
of the open ball of radius two is covered by some concentric subball.
The result holds also for p = 1. -/
theorem BTSolution.rough_interior_W2p (hs : BTSolution (interiorBall o) u f)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) (hl : Lower o (root f) L)
    (hr : 0 < r) (hr' : r < 2) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    RoughPoisson.W2p o r u p := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  obtain ⟨B,hB,h⟩ := rough_interior_laplacian o hn hα hα1 hK hm hL
    (⨍ z in ball o 2, root f z) hR'
  have hΔ := h u f hs grad hf hfloor hl le_rfl
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := potential_extension hpos hK grad
  exact RoughPoisson.W2p_of_laplacian (grad.one hpos) hv he hB.le hΔ hr hR hR' p hp hp'

end PDEWeak
