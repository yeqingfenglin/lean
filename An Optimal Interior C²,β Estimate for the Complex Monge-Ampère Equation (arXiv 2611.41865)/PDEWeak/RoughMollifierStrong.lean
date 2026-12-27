import PDEWeak.RoughMollifierLp
import PDEWeak.RoughPoissonMollify
import PDEWeak.RoughSobolevLimit

/-!
# Strong L² approximation of real weak Hessian entries

Both the potential and each chosen weak derivative can be extended by
zero before convolution on a smaller ball. The resulting L² limits
identify the derivative there by testing the smooth approximations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set Filter PshLines
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson
open Rough
variable {n : ℕ} {o : ComplexModel n} {u F : ComplexModel n → ℝ} {R r : ℝ}
local notation "X" => ComplexModel n

private theorem restrict_approximation (hF : MemLp F 2 (volume.restrict (ball o R)))
    (hi : r + 1/32 ≤ R) {T : ℕ → X → ℝ}
    (he : ∀ z ∈ ball o r, ∀ j, T j z = approx ((ball o R).indicator F) j z) :
    Tendsto (fun j => eLpNorm (fun z => T j z - F z) 2 (volume.restrict (ball o r)))
      atTop (𝓝 0) := by
  have hG : MemLp ((ball o R).indicator F) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (approx_tendsto_L2 hG) (fun _ => zero_le) ?_
  intro j
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [he z hz j,indicator_of_mem (ball_subset_ball (show r ≤ R by linarith) hz)]

theorem approx_tendsto_L2_on_ball (hu : MemLp u 2 (volume.restrict (ball o R)))
    (hi : r + 1/32 ≤ R) :
    Tendsto (fun j => eLpNorm (fun z => approx u j z - u z) 2 (volume.restrict (ball o r)))
      atTop (𝓝 0) := by
  refine restrict_approximation hu hi ?_
  intro z hz j
  unfold approx mollify translationPairing
  apply integral_congr_ae
  filter_upwards with y
  by_cases ht : (bump n j).normed volume (y-z) = 0
  · rw [ht,mul_zero,mul_zero]
  rw [indicator_of_mem (bump_support hi hz j (subset_tsupport _ ht))]

/-- The same representative is the almost everywhere and strong L² limit
of the smooth directional Hessians on every admissible smaller ball. -/
theorem W2p.real_approximation (h : W2p o R u 2) (hu : Continuous u)
    (hi : r + 1/32 ≤ R) (a b : X) :
    ∃ F : X → ℝ, Entry o r u a b F ∧ MemLp F 2 (volume.restrict (ball o r)) ∧
      (∀ᵐ z ∂volume.restrict (ball o r),
        Tendsto (fun j => realHessian (approx u j) z a b) atTop (𝓝 (F z))) ∧
      Tendsto (fun j => eLpNorm (fun z => realHessian (approx u j) z a b - F z) 2
        (volume.restrict (ball o r))) atTop (𝓝 0) := by
  obtain ⟨F,hF,hE⟩ := h.second a b
  have hm : volume.restrict (ball o r) ≤ volume.restrict (ball o R) :=
    Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl
  have ht := restrict_approximation hF hi
    (T := fun j z => realHessian (approx u j) z a b) (fun _ hz => hE.mollify_eq hu hi hz)
  refine ⟨F,?_,hF.mono_measure hm,hE.ae_mollify hu hF (by norm_num) hi,ht⟩
  apply Entry.of_limit (q := approx u) (fun j => (contDiff_infty.mp (smooth hu j) 2).contDiffOn)
    (h.zero.mono_measure hm) (hF.mono_measure hm) (approx_tendsto_L2_on_ball h.zero hi)
  simpa only [realHessian_eq_fderiv] using ht

end PDEWeak.RoughPoisson
