import PDEWeak.RoughNewtonDecomposition
import PDEWeak.RoughNewtonSum

/-!
# The real distributional Hessian of u

Add the weak Hessian of Γ * (η Δu) and the classical Hessian
of the smooth harmonic part. All estimates precede the passage
from the distributional bound to the Lipschitz gradient.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Annuli InteriorCMA.Poisson
noncomputable section
namespace PDEWeak.RoughNewton
variable {n : ℕ} {o x y : ComplexModel n} {u v w F p q : ComplexModel n → ℝ}
  {M H A B U r s : ℝ}
local notation "X" => ComplexModel n

/-- Completion of the real Hessian estimate in Section 4. -/
theorem hessian_from_newton (hn : 2 ≤ n) (hM : 0 ≤ M) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (u : X → ℝ), Continuous u →
      (∀ z ∈ ball o 2, |u z| ≤ U) → LaplacianDensity o (3/2) u B →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ z ∈ ball o (3/2),
        0 ≤ normalized u t z ∧ normalized u t z ≤ M) →
      (∀ t, 0 < t → t ≤ 1/8 → ∀ x ∈ ball o 1, WeakHarnack (normalized u t) x H) →
      BoundedHessian o u C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := laplacian_potential_bound hn hM hH hB
  obtain ⟨D,hD,hh⟩ := harmonic_part hn hB hU
  have hm : 0 < ∫ y : X, rho n y := mass_pos n
  refine ⟨C/(∫ y : X, rho n y)+D, by positivity,?_⟩
  intro o u hu hb hΔ hv hhar
  obtain ⟨w,hw,hw',he⟩ := hΔ
  have he' : Represents o u w := he
  obtain ⟨hi,hi'⟩ := mask_data hB hw hw'
  have hpot := (h o u w hu he' hi hi' hv hhar).of_newtonPotential hn
  obtain ⟨hc,F,hF,_,heq,hb'⟩ := hh o u w hu hb he' hi hi'
  have hin : ball o 1 ⊆ ball o (5/4) := ball_subset_ball (by norm_num)
  exact hpot.add_smooth (hc.mono hin) hF hb' (heq.mono hin)

end PDEWeak.RoughNewton
