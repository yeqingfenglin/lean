import PDEWeak.RoughNewtonBounded
import PDEWeak.RoughPoissonGreen

/-!
# Adding the smooth remainder to a potential

The distributional Hessian entries add on compactly supported tests.
The resulting bound only uses the two interior Hessian bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open MeasureTheory Metric Set
open scoped ContDiff ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton
open RoughPoisson

variable {n : ℕ} {o : ComplexModel n} {v u F : ComplexModel n → ℝ} {A B : ℝ}
local notation "X" => ComplexModel n

private theorem integrable_local_product (hv : ContinuousOn v (ball o 1))
    {ψ : X → ℝ} (hψ : Continuous ψ) (ht : tsupport ψ ⊆ ball o 1) :
    Integrable (fun x => v x * ψ x) volume := by
  have hc : IsCompact (tsupport ψ) :=
    (isCompact_closedBall o 1).of_isClosed_subset isClosed_closure (ht.trans ball_subset_closedBall)
  apply (((hv.mono ht).mul hψ.continuousOn).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The Hessian bound is local in both summands. No regularity of the
chosen representative of the sum is required outside the ball. -/
theorem BoundedHessian.add_smooth (h : BoundedHessian o v A)
    (hv : ContinuousOn v (ball o 1)) (hs : ContDiff ℝ ∞ F)
    (hb : ∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B)
    (he : EqOn u (v + F) (ball o 1)) : BoundedHessian o u (A+B) := by
  intro a b ha hb'
  obtain ⟨G,hG,hg,hA⟩ := h a b ha hb'
  let H (x : X) := fderiv ℝ (fderiv ℝ F) x a b
  have hH : Entry o 1 F a b H := classical_entry
    (fun _ _ => (contDiff_infty.mp hs 2).contDiffAt) a b
  have hB : ∀ᵐ x ∂volume.restrict (ball o 1), |H x| ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h₁ := (fderiv ℝ (fderiv ℝ F) x).le_of_opNorm_le (hb x hx) a
    rw [ha, mul_one] at h₁
    have h₂ := (fderiv ℝ (fderiv ℝ F) x a).le_of_opNorm_le h₁ b
    rwa [hb', mul_one, Real.norm_eq_abs] at h₂
  have hh : MemLp H ∞ (volume.restrict (ball o 1)) :=
    memLp_top_of_bound (smooth_second hs a b).continuous.aestronglyMeasurable B
      (by simpa only [Real.norm_eq_abs] using hB)
  refine ⟨G + H, ?_, hg.add hh, ?_⟩
  · intro ψ hψ ht
    have hs₂ := (smooth_second hψ a b).continuous
    have ht₂ := (support_second ψ a b).trans ht
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (test_integrable hg le_top hψ ht) (test_integrable hh le_top hψ ht),
      hG ψ hψ ht, hH ψ hψ ht,
      ← integral_add (integrable_local_product hv hs₂ ht₂)
        (integrable_local_product hs.continuous.continuousOn hs₂ ht₂)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← add_mul]
    by_cases hx : x ∈ ball o 1
    · rw [he hx, Pi.add_apply]
    have hz := image_eq_zero_of_notMem_tsupport (mt (@ht₂ x) hx)
    change fderiv ℝ (fderiv ℝ ψ) x a b = 0 at hz
    rw [hz, mul_zero, mul_zero]
  filter_upwards [hA,hB] with x hx hy
  exact (abs_add_le _ _).trans (add_le_add hx hy)

end PDEWeak.RoughNewton
