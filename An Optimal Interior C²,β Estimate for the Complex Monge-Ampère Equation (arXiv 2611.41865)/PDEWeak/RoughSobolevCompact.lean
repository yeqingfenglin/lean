import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Local Lipschitz regularity and weak derivatives

For a locally Lipschitz map into a finite dimensional space, extend from
a compact neighborhood of the test support. This identifies the actual
Fréchet derivative almost everywhere and gives a local bound in every
Lebesgue space, including the endpoint.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
namespace PDEWeak.RoughSobolev

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {Ω K : Set E} {G : E → F}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem extend (hΩ : IsOpen Ω) (hG : LocallyLipschitzOn Ω G)
    (hK : IsCompact K) (hi : K ⊆ Ω) :
    ∃ (C : ℝ≥0) (W : E → F), LipschitzWith C W ∧ ∀ x ∈ K, G =ᶠ[𝓝 x] W := by
  obtain ⟨δ,hδ,hs⟩ := hK.exists_cthickening_subset_open hΩ hi
  obtain ⟨D,hD⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hK.cthickening (hG.mono hs)
  obtain ⟨W,hW,he⟩ := hD.extend_finite_dimension
  exact ⟨_,W,hW,fun x hx => he.eventuallyEq_of_mem
    (mem_nhdsSet_iff_forall.mp (cthickening_mem_nhdsSet K hδ) x hx)⟩

theorem ae_diff (hΩ : IsOpen Ω) (hG : LocallyLipschitzOn Ω G) :
    ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ G x := by
  let _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hc : IsSigmaCompact Ω := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨s,hs,hs'⟩ := hc
  rw [← hs', ae_restrict_iUnion_iff]
  intro i
  obtain ⟨C,W,hW,he⟩ := extend hΩ hG (hs i) ((subset_iUnion s i).trans_eq hs')
  filter_upwards [ae_restrict_of_ae (hW.ae_differentiableAt (μ := volume)),
    ae_restrict_mem (hs i).measurableSet] with x hx hx'
  exact hx.congr_of_eventuallyEq (he x hx')

theorem memLp_compact (p : ℝ≥0∞) (hG : LocallyLipschitzOn Ω G)
    (hK : IsCompact K) (hi : K ⊆ Ω) :
    MemLp G p (volume.restrict K) := by
  have hc := hG.continuousOn.mono hi
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  apply MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) M
  exact ae_restrict_of_forall_mem hK.measurableSet hM

theorem memLp_fderiv (p : ℝ≥0∞) (hΩ : IsOpen Ω) (hG : LocallyLipschitzOn Ω G)
    (hK : IsCompact K) (hi : K ⊆ Ω) :
    MemLp (fderiv ℝ G) p (volume.restrict K) := by
  obtain ⟨C,W,hW,he⟩ := extend hΩ hG hK hi
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  apply MemLp.of_bound (measurable_fderiv ℝ G).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [(he x hx).fderiv_eq]
  exact norm_fderiv_le_of_lipschitz ℝ hW

/-- Weak directional derivative tested against any scalar functional.
The ambient Lipschitz extension is used only near the support of the test. -/
theorem integral_fderiv (hΩ : IsOpen Ω) (hG : LocallyLipschitzOn Ω G)
    (B : F →L[ℝ] ℝ) (a : E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, ψ x * B (fderiv ℝ G x a)) =
      -(∫ x in Ω, fderiv ℝ ψ x a * B (G x)) := by
  obtain ⟨C,W,hW,he⟩ := extend hΩ hG hc ht
  obtain ⟨D,hl⟩ := hψ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have h := (B.lipschitz.comp hW).integral_lineDeriv_mul_eq (μ := volume) hl hc a
  have hψ' (x : E) : lineDeriv ℝ ψ x (-a) = -(fderiv ℝ ψ x a) := by
    rw [(((hψ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt (-a)).lineDeriv,map_neg]
  simp only [hψ',neg_mul,integral_neg] at h
  have hzero {x : E} (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x a = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
  have hleft : (∫ x in Ω, ψ x * B (fderiv ℝ G x a)) =
      ∫ x, lineDeriv ℝ (B ∘ W) x a * ψ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx),zero_mul])]
    apply integral_congr_ae
    filter_upwards [hW.ae_differentiableAt (μ := volume)] with x hx
    by_cases hs : x ∈ tsupport ψ
    · have hf := B.hasFDerivAt.comp x hx.hasFDerivAt
      rw [(he x hs).fderiv_eq,(hf.hasLineDerivAt a).lineDeriv,mul_comm]
      rfl
    rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,mul_zero]
  have hright : (∫ x in Ω, fderiv ℝ ψ x a * B (G x)) =
      ∫ x, fderiv ℝ ψ x a * (B ∘ W) x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzero (mt (@ht x) hx),zero_mul])]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hs : x ∈ tsupport ψ
    · rw [(he x hs).eq_of_nhds,Function.comp_apply]
    rw [hzero hs,zero_mul,zero_mul]
  rw [hleft,hright]
  exact h

end PDEWeak.RoughSobolev
