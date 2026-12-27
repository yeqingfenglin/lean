import PDEWeak.RoughPoissonSpace
import PDEWeak.RoughHessianWeak

/-!
# Convergence of mollified second derivatives

Test the weak Hessian against each translate of the mollifier. The
usual differentiation theorem applies to its zero extension from the
larger ball and yields pointwise convergence almost everywhere.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Set Filter PshLines
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
noncomputable section
namespace PDEWeak.RoughPoisson
open Rough
variable {n : ℕ} {o z a b : ComplexModel n} {u F : ComplexModel n → ℝ}
  {R r : ℝ} {p : ℝ≥0∞}
local notation "X" => ComplexModel n

theorem Entry.mollify_eq (h : Entry o R u a b F) (hu : Continuous u)
    (hi : r + 1/32 ≤ R) (hz : z ∈ ball o r) (j : ℕ) :
    realHessian (approx u j) z a b = approx ((ball o R).indicator F) j z := by
  have hs : tsupport (kernel j z) ⊆ ball o R := bump_support hi hz j
  calc
    _ = ∫ y, u y * realHessian (kernel j z) y a b := by
      unfold approx mollify
      rw [realHessian_translationPairing hu.locallyIntegrable
        (bump n j).hasCompactSupport_normed (bump n j).contDiff_normed]
      apply integral_congr_ae
      filter_upwards with y
      exact congrArg (u y * ·) (realHessian_comp_sub _ z y a b).symm
    _ = ∫ y, F y * kernel j z y := by
      simp_rw [realHessian_eq_fderiv]
      exact (h _ (kernel_contDiff j z) hs).symm
    _ = _ := by
      unfold approx mollify translationPairing
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ ball o R
      · rw [indicator_of_mem hy]; rfl
      have he := image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)
      rw [he, indicator_of_notMem hy, mul_zero, zero_mul]

theorem Entry.ae_mollify (h : Entry o R u a b F) (hu : Continuous u)
    (hF : MemLp F p (volume.restrict (ball o R))) (hp : 1 ≤ p)
    (hi : r + 1/32 ≤ R) :
    ∀ᵐ z ∂volume.restrict (ball o r),
      Tendsto (fun j => realHessian (approx u j) z a b) atTop (𝓝 (F z)) := by
  have : IsFiniteMeasure (volume.restrict (ball o R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hG : Integrable ((ball o R).indicator F) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hF.integrable hp)
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_tendsto_mollify volume hG.locallyIntegrable
      (1/32) (by norm_num))] with z hz ht
  have hlim : Tendsto (fun j => approx ((ball o R).indicator F) j z) atTop
      (𝓝 ((ball o R).indicator F z)) := ht
  rw [indicator_of_mem (ball_subset_ball (show r ≤ R by linarith) hz)] at hlim
  exact hlim.congr fun j => (h.mollify_eq hu hi hz j).symm

theorem W2p.real_limit (h : W2p o R u p) (hu : Continuous u) (hp : 1 ≤ p)
    (hi : r + 1/32 ≤ R) (a b : X) :
    ∃ F : X → ℝ, Entry o R u a b F ∧ MemLp F p (volume.restrict (ball o R)) ∧
      ∀ᵐ z ∂volume.restrict (ball o r),
        Tendsto (fun j => realHessian (approx u j) z a b) atTop (𝓝 (F z)) := by
  obtain ⟨F,hF,hE⟩ := h.second a b
  exact ⟨F,hE,hF,hE.ae_mollify hu hF hp hi⟩

end PDEWeak.RoughPoisson
