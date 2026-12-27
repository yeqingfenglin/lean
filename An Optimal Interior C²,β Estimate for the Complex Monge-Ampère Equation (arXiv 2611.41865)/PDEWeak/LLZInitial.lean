import PDEWeak.LLZInitialPoisson
import PDEWeak.LLZInitialScale
import PDEWeak.LLZEndpointCampanato
import PshLines.FirstPass.SmoothPshHessian

/-!
# A first positive Hölder exponent

At each centre and radius a smooth model with a controlled Laplacian
suffices. No compatibility between the affine normalizations is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Laplacian InteriorCMA
open scoped ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
open Initial Campanato

variable {n : ℕ}
local notation "X" => ComplexModel n

theorem llz_initial (o : X) {β D R : ℝ} (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1)
    (hD : 1 ≤ D) (hR : 0 < R) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ u : X → ℝ,
      (∀ p ∈ ball o (9/8), ∀ r : ℝ, 0 < r → r ≤ R →
        ∃ (v : X → ℝ) (c : ℝ) (L : X →L[ℝ] ℝ), ContDiff ℝ ∞ v ∧
          (∀ x ∈ closedBall (0:X) (1/16), |zoom p r u x - v x| ≤ D*r^β) ∧
          (∀ x ∈ closedBall (0:X) (1/16), |v x - (c + L x)| ≤ D*r^(-(β/64))) ∧
          (∀ x ∈ closedBall (0:X) (1/16), |Δ v x - Δ v 0| ≤ D*r^(-(β/64))*‖x‖) ∧
          |Δ v 0| ≤ D*r^(-(β/64))) →
      ContDiffOn ℝ 2 u (ball o (9/8)) ∧
      ∀ x ∈ ball o (9/8), ∀ y ∈ ball o (9/8),
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C*dist y x^γ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P,hP,h⟩ := poisson_with_affine X
  obtain ⟨S,hS,hs⟩ := radii hβ hR
  have hD' : 0 < D := one_pos.trans_le hD
  have hγ : 0 < β/16 := by positivity
  obtain ⟨C,hC,hc⟩ := of_approx_radius_full o (show (0:ℝ) < 9/8 by norm_num)
    hγ (show 0 < D+P*D by positivity) hS
  refine ⟨β/16,C,hγ,hC,?_⟩
  intro u hu
  apply hc u
  intro p hp s hs' hsS
  obtain ⟨r,hr,hrR,hr',ht,he⟩ := hs s hs' hsS
  obtain ⟨v,c,L,hv,hcmp,hb,hd,h₀⟩ := hu p hp r hr hrR
  have hv' := h v c L _ (by positivity : 0 ≤ D*r^(-(β/64))) hv hb hd h₀
    (r^(β/4)) (by positivity) ht
  rw [he]
  exact comparison_unzoom hr (ht.trans (by norm_num)) hcmp hv'
    (two_errors hβ hβ1 hD'.le hP hr hr')

end PDEWeak
