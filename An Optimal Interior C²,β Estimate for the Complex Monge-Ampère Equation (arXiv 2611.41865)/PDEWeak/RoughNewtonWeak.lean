import PDEWeak.RoughNewtonOuter
import PDEWeak.RoughPoissonEntry
import InteriorCMA.WeakLimit

/-!
# Distributional limit of the regularized Newton Hessians

Weak compactness is applied to each shifted directional Hessian on
the unit ball. Two integrations by parts identify its limit by testing
the original potentials, which converge pointwise with a common bound.
No pointwise convergence of their derivatives is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open MeasureTheory Metric Set Filter InteriorCMA
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton
open RoughPoisson.Energy
variable {n : ℕ} {o : ComplexModel n} {v : ℕ → ComplexModel n → ℝ}
  {F φ ψ : ComplexModel n → ℝ} {M A : ℝ}
local notation "X" => ComplexModel n

private theorem move_one (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (a : X) :
    (∫ x, φ x * d a ψ x) = -∫ x, d a φ x * ψ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := a) (f := φ) (g := ψ)
    (((smooth hφ a).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (compact hc a).mul_right)
    ((hφ.continuous.mul (smooth hψ a).continuous).integrable_of_hasCompactSupport hc.mul_right)
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hψ.differentiable (by simp) x)

private theorem move_two (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (a b : X) :
    (∫ x, φ x * fderiv ℝ (fderiv ℝ ψ) x a b) =
      ∫ x, ψ x * fderiv ℝ (fderiv ℝ φ) x a b := by
  have he := move_one hφ hc (smooth hψ b) a
  rw [d2 hψ,move_one (smooth hφ a) (compact hc a) hψ b,neg_neg,
    swap hφ b a,d2 hφ] at he
  exact he.trans (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _))

private theorem test_limit (hM : 0 ≤ M)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (ball o 1)))
    (hb : ∀ j, ∀ x ∈ ball o 1, |v j x| ≤ M)
    (ht : ∀ x ∈ ball o 1, Tendsto (fun j => v j x) atTop (𝓝 (F x)))
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball o 1) (a b : X) :
    Tendsto (fun j => ∫ x, v j x * fderiv ℝ (fderiv ℝ φ) x a b)
      atTop (𝓝 (∫ x, F x * fderiv ℝ (fderiv ℝ φ) x a b)) := by
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  let w (x : X) := fderiv ℝ (fderiv ℝ φ) x a b
  have hw : Continuous w := (RoughPoisson.smooth_second hφ a b).continuous
  have hwc : HasCompactSupport w := by
    unfold w
    rw [← d2 hφ]
    exact compact (compact hc b) a
  have hz {x : X} (hx : x ∉ ball o 1) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => hs (RoughPoisson.support_second φ a b h)) hx)
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => v j x * w x) volume := by
    have hi := (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hv j)
    apply (hi.mul hw.aestronglyMeasurable).congr
    filter_upwards with x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ ball o 1
    · rw [indicator_of_mem hx]
    rw [hz hx,mul_zero,mul_zero]
  apply tendsto_integral_of_dominated_convergence (fun x => M * ‖w x‖)
    hm
    ((hw.integrable_of_hasCompactSupport hwc).norm.const_mul M)
  · intro j
    filter_upwards with x
    change ‖v j x * w x‖ ≤ M * ‖w x‖
    rw [norm_mul,Real.norm_eq_abs]
    by_cases hx : x ∈ ball o 1
    · exact mul_le_mul_of_nonneg_right (hb j x hx) (norm_nonneg _)
    rw [hz hx,norm_zero,mul_zero]
    exact mul_nonneg hM le_rfl
  filter_upwards with x
  change Tendsto (fun j => v j x * w x) atTop (𝓝 (F x * w x))
  by_cases hx : x ∈ ball o 1
  · exact (ht x hx).mul_const _
  simp [hz hx]

/-- Closure for one weak directional derivative under bounded pointwise
convergence of the functions. The Hessian entries need not converge pointwise. -/
theorem weak_entry_limit (_hA : 0 ≤ A) (hM : 0 ≤ M)
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict (ball o 1)))
    (hb : ∀ j, ∀ x ∈ ball o 1, |v j x| ≤ M)
    (ht : ∀ x ∈ ball o 1, Tendsto (fun j => v j x) atTop (𝓝 (F x)))
    (a b : X) (hc : ∀ j, ∃ W : X → ℝ, RoughPoisson.Entry o 1 (v j) a b W ∧
      MemLp W ∞ (volume.restrict (ball o 1)) ∧ ∀ᵐ x ∂volume.restrict (ball o 1), |W x| ≤ A) :
    ∃ G : X → ℝ, RoughPoisson.Entry o 1 F a b G ∧
      MemLp G ∞ (volume.restrict (ball o 1)) ∧ ∀ᵐ x ∂volume.restrict (ball o 1), |G x| ≤ A := by
  let μ := (volume : Measure X).restrict (ball o 1)
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let L := Ultrafilter.of (atTop : Filter ℝ)
  choose w hw hwM hwB using hc
  let s (t : ℝ) (x : X) := A + w ⌊t⌋₊ x
  have hs : ∀ᶠ t in (L : Filter ℝ), AEStronglyMeasurable (s t) μ ∧
      ∀ᵐ x ∂μ, 0 ≤ s t x ∧ s t x ≤ 2*A := by
    filter_upwards with t
    refine ⟨aestronglyMeasurable_const.add (hwM ⌊t⌋₊).1,?_⟩
    filter_upwards [hwB ⌊t⌋₊] with x hh
    unfold s
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    constructor <;> linarith only [hl,hu]
  obtain ⟨g,hi,hbG,hg⟩ := weak_bounded_limit L s hs
  let G (x : X) := g x - A
  have hG : ∀ᵐ x ∂μ, |G x| ≤ A := by
    filter_upwards [hbG] with x hx
    unfold G
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨G,?_,MemLp.of_bound (hi.sub (integrable_const A)).aestronglyMeasurable A ?_,hG⟩
  · intro ψ hψ hsub
    have hcomp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) ((subset_tsupport _).trans (hsub.trans ball_subset_closedBall))
    have ht' : Tendsto (fun j => ∫ x, ψ x * w j x) atTop
        (𝓝 (∫ x, F x * fderiv ℝ (fderiv ℝ ψ) x a b)) := by
      refine (test_limit hM hv hb ht hψ hsub a b).congr fun j => ?_
      rw [← hw j ψ hψ hsub]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    have htL := (ht'.comp (tendsto_nat_floor_atTop (α := ℝ))).mono_left
      (show (L : Filter ℝ) ≤ atTop from Ultrafilter.of_le _)
    have hI : Integrable (fun x => ψ x * A) μ :=
      (hψ.continuous.integrable_of_hasCompactSupport hcomp).mul_const A
    have hJ : Integrable (fun x => ψ x * g x) μ :=
      hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ.continuous hcomp
    have he : Tendsto (fun t => ∫ x, ψ x * s t x ∂μ) (L : Filter ℝ)
        (𝓝 ((∫ x, ψ x * A ∂μ) + ∫ x, F x * fderiv ℝ (fderiv ℝ ψ) x a b)) := by
      refine (tendsto_const_nhds.add htL).congr (fun t => ?_)
      change (∫ x, ψ x * A ∂μ) + (∫ x, ψ x * w ⌊t⌋₊ x) = ∫ x, ψ x * s t x ∂μ
      have hK : Integrable (fun x => ψ x * w ⌊t⌋₊ x) μ :=
        ((hwM _).integrable (by simp)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          hψ.continuous hcomp
      simp only [s,mul_add]
      rw [integral_add hI hK]
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx),zero_mul]
    have heq := tendsto_nhds_unique he (hg ψ (hψ.continuous.memLp_of_hasCompactSupport hcomp))
    have hp : (∫ x, G x * ψ x) = ∫ x, ψ x * G x ∂μ := by
      unfold μ
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx),zero_mul])]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hp]
    simp only [G,mul_sub]
    rw [integral_sub hJ hI,← heq,add_sub_cancel_left]
  · simpa only [Real.norm_eq_abs] using hG

/-- For every pair of unit directions the limiting distribution is
represented by an essentially bounded function with the same bound. -/
theorem weak_hessian_limit (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hb : ∀ j, ∀ x ∈ ball o 1, |v j x| ≤ M)
    (hc : ∀ j, ∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ A)
    (ht : ∀ x ∈ ball o 1, Tendsto (fun j => v j x) atTop (𝓝 (F x)))
    (a b : X) (ha : ‖a‖ = 1) (hb' : ‖b‖ = 1) :
    ∃ G : X → ℝ, RoughPoisson.Entry o 1 F a b G ∧
      MemLp G ∞ (volume.restrict (ball o 1)) ∧ ∀ᵐ x ∂volume.restrict (ball o 1), |G x| ≤ A := by
  apply weak_entry_limit hA hM (fun j => (hv j).continuous.aestronglyMeasurable) hb ht a b
  intro j
  let w (x : X) := fderiv ℝ (fderiv ℝ (v j)) x a b
  have hw : Continuous w := (RoughPoisson.smooth_second (hv j) a b).continuous
  have hwB : ∀ᵐ x ∂volume.restrict (ball o 1), |w x| ≤ A :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
      (second_norm _ x ha hb').trans (hc j x hx)
  refine ⟨w,?_,memLp_top_of_bound hw.aestronglyMeasurable A ?_,hwB⟩
  · intro ψ hψ hs
    have hcomp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
    exact (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)).trans
      (move_two hψ hcomp (hv j) a b)
  simpa only [Real.norm_eq_abs] using hwB

end PDEWeak.RoughNewton
