import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Bounded weak limits on a finite measure space

Weak-star compactness and the Hilbert space representation theorem give
a single density for all the limiting pairings. Indicator functions
recover both pointwise bounds almost everywhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace InteriorCMA

theorem weak_hilbert_limit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (F : Ultrafilter ℝ) (v : ℝ → X) {B : ℝ}
    (hb : ∀ᶠ t in (F : Filter ℝ), ‖v t‖ ≤ B) :
    ∃ w : X, ∀ y : X, Tendsto (fun t => ⟪v t, y⟫) (F : Filter ℝ) (𝓝 ⟪w, y⟫) := by
  let T (t : ℝ) : WeakDual ℝ X := StrongDual.toWeakDual (toDual ℝ X (v t))
  have h : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) B ∈ F.map T := by
    change ∀ᶠ t in (F : Filter ℝ), toDual ℝ X (v t) ∈ closedBall (0 : StrongDual ℝ X) B
    simpa [mem_closedBall] using hb
  obtain ⟨q,_,hq⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) B).ultrafilter_le_nhds'
    (F.map T) h
  have ht : Tendsto T (F : Filter ℝ) (𝓝 q) := hq
  refine ⟨(toDual ℝ X).symm (WeakDual.toStrongDual q),?_⟩
  intro y
  rw [toDual_symm_apply]
  exact ((WeakDual.eval_continuous y).tendsto q).comp ht

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

theorem weak_bounded_limit (F : Ultrafilter ℝ) (v : ℝ → E → ℝ) {C : ℝ}
    (hv : ∀ᶠ t in (F : Filter ℝ), AEStronglyMeasurable (v t) μ ∧
      ∀ᵐ x ∂μ, 0 ≤ v t x ∧ v t x ≤ C) :
    ∃ w : E → ℝ, Integrable w μ ∧ (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ C) ∧
      ∀ f : E → ℝ, MemLp f 2 μ → Tendsto (fun t => ∫ x, f x * v t x ∂μ)
        (F : Filter ℝ) (𝓝 (∫ x, f x * w x ∂μ)) := by
  classical
  let r (t : ℝ) : Lp ℝ 2 μ := if h : MemLp (v t) 2 μ then h.toLp (v t) else 0
  have hr : ∀ᶠ t in (F : Filter ℝ), r t =ᵐ[μ] v t ∧ ∀ᵐ x ∂μ, 0 ≤ r t x ∧ r t x ≤ C := by
    filter_upwards [hv] with t ht
    have hm : MemLp (v t) 2 μ := MemLp.of_bound ht.1 C (by
      filter_upwards [ht.2] with x hx
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2)
    have he : r t =ᵐ[μ] v t := by
      unfold r
      rw [dif_pos hm]
      exact hm.coeFn_toLp
    refine ⟨he,?_⟩
    filter_upwards [he,ht.2] with x hx hx'
    rwa [hx]
  have hc : MemLp (fun _ : E => C) 2 μ := memLp_const _
  have hb : ∀ᶠ t in (F : Filter ℝ), ‖r t‖ ≤ ‖hc.toLp _‖ := by
    filter_upwards [hr] with t ht
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht.2,hc.coeFn_toLp] with x hx hcx
    rw [hcx, Real.norm_of_nonneg hx.1, Real.norm_eq_abs]
    exact hx.2.trans (le_abs_self _)
  obtain ⟨w,hw⟩ := weak_hilbert_limit F r hb
  have hi : Integrable w μ := (Lp.memLp w).integrable (by norm_num)
  have hset (s : Set E) (hs : MeasurableSet s) (hf : μ s < ∞) :
      0 ≤ (∫ x in s, w x ∂μ) ∧ (∫ x in s, w x ∂μ) ≤ ∫ _ in s, C ∂μ := by
    have h := hw (indicatorConstLp 2 hs hf.ne (1:ℝ))
    simp_rw [real_inner_comm (indicatorConstLp 2 hs hf.ne (1:ℝ)) _,
      L2.inner_indicatorConstLp_one] at h
    constructor
    · apply ge_of_tendsto h
      filter_upwards [hr] with t ht
      exact integral_nonneg_of_ae (ae_restrict_of_ae (ht.2.mono fun _ hx => hx.1))
    · apply le_of_tendsto h
      filter_upwards [hr] with t ht
      exact integral_mono_ae ((Lp.memLp (r t)).integrable (by norm_num)).integrableOn
        (integrableOn_const hf.ne) (ae_restrict_of_ae (ht.2.mono fun _ hx => hx.2))
  refine ⟨w,hi,?_,?_⟩
  · exact (ae_nonneg_of_forall_setIntegral_nonneg hi (fun s hs hf => (hset s hs hf).1)).and
      (ae_le_of_forall_setIntegral_le hi (integrable_const C) (fun s hs hf => (hset s hs hf).2))
  intro f hf
  have h := hw (hf.toLp f)
  simp_rw [real_inner_comm (hf.toLp f) _, L2.inner_def, Real.inner_apply] at h
  have he (u : Lp ℝ 2 μ) : (∫ x, hf.toLp f x * u x ∂μ) = ∫ x, f x * u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  simp_rw [he] at h
  refine h.congr' ?_
  filter_upwards [hr] with t ht
  exact integral_congr_ae (ht.1.mono fun x hx => congrArg (f x * ·) hx)

end InteriorCMA
