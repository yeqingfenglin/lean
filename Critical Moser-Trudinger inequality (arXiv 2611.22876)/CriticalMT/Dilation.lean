import CriticalMT.Normalization
import KEBall.BedfordTaylorCommonRegularization
import KEBall.BedfordTaylorObstacleMaximality
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling a bounded domain into the unit ball

The real Jacobian of the dilation cancels its effect on the complex
Monge–Ampère density. The power-exponential integral acquires precisely
the volume factor `R^(2*n)`. The initial domain can be any open subset
of the ball of radius `R` centered at the origin.

The change of variables and the second-derivative calculation adapt
`KEBall/BedfordTaylorBallDilation.lean` (Apache 2.0). The local density
calculation below avoids importing the fiber-curvature development.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric Set TopologicalSpace
open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
  (isSmoothPshOn_of_psh IsSmoothPshOn IsLocallyBoundedPshOn smoothDensity smoothMeasure
    RelativelyCompactIn IsDecreasingApproximation locallyIntegrableOn_of_plurisubharmonicOn_real)
open PshLines.Regularization.HolomorphicPullback
open scoped ContDiff ENNReal Topology

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u : ComplexModel n → ℝ} {R : ℝ}

private theorem lintegral_smul_preimage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] {s : Set V} (hs : MeasurableSet s)
    (f : V → ℝ≥0∞) (hR : 0 < R) :
    ENNReal.ofReal (R ^ Module.finrank ℝ V) *
      (∫⁻ x in (fun x : V => R • x) ⁻¹' s, f (R • x) ∂μ) =
      ∫⁻ x in s, f x ∂μ := by
  let g := s.indicator f
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit : V ≃ₜ V).toMeasurableEquiv
  have hI : (∫⁻ x, g (R • x) ∂μ) = ∫⁻ y, g y ∂Measure.map (fun x => R • x) μ :=
    (lintegral_map_equiv g e).symm
  have he : (fun x => g (R • x)) =
      ((fun x : V => R • x) ⁻¹' s).indicator (fun x => f (R • x)) := by
    funext x
    by_cases hx : R • x ∈ s
    · exact (indicator_of_mem hx f).trans (indicator_of_mem hx _).symm
    · exact (indicator_of_notMem hx f).trans (indicator_of_notMem hx _).symm
  have hpre : MeasurableSet ((fun x : V => R • x) ⁻¹' s) :=
    hs.preimage (continuous_id.const_smul R).measurable
  rw [Measure.map_addHaar_smul μ hR.ne', abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)),
    lintegral_smul_measure, smul_eq_mul, he, lintegral_indicator hpre] at hI
  unfold g at hI
  rw [lintegral_indicator hs] at hI
  rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one, one_mul]

/-- Inverse image of the domain by multiplication by `R`. -/
def dilatedDomain (Ω : Opens (ComplexModel n)) (R : ℝ) : Opens (ComplexModel n) :=
  ⟨(fun x : ComplexModel n => R • x) ⁻¹' (Ω : Set (ComplexModel n)),
    Ω.isOpen.preimage (continuous_id.const_smul R)⟩

theorem dilatedDomain_le_unitBall (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) :
    dilatedDomain Ω R ≤ complexUnitBall n := by
  intro x hx
  have h : ‖R • x‖ < R := mem_ball_zero_iff.mp (hΩ hx)
  rw [norm_smul, Real.norm_of_nonneg hR.le] at h
  exact mem_ball_zero_iff.mpr ((mul_lt_iff_lt_one_right hR).mp h)

theorem domainIntegral_dilate (hR : 0 < R) (Ω : Opens (ComplexModel n)) (a : ℝ)
    (u : ComplexModel n → ℝ) :
    ENNReal.ofReal (R ^ (2 * n)) *
      domainIntegral (dilatedDomain Ω R) a (fun x => u (R • x)) =
      domainIntegral Ω a u := by
  have : (volume0 n).IsAddHaarMeasure := by
    unfold volume0
    exact Measure.IsAddHaarMeasure.smul _ (by positivity) ENNReal.ofReal_ne_top
  let S := (complexCoordinates n) ⁻¹' (Ω : Set (ComplexModel n))
  have hS : MeasurableSet S :=
    Ω.isOpen.measurableSet.preimage (complexCoordinates n).continuous.measurable
  have hpre : (complexCoordinates n) ⁻¹' (dilatedDomain Ω R : Set (ComplexModel n)) =
      (fun x : E n => R • x) ⁻¹' S := by
    ext x
    change R • complexCoordinates n x ∈ Ω ↔ complexCoordinates n (R • x) ∈ Ω
    rw [map_smul]
  unfold domainIntegral
  rw [hpre]
  simpa only [map_smul, finrank_E] using lintegral_smul_preimage (volume0 n) hS
    (fun x => ENNReal.ofReal (Real.exp (a * |u (complexCoordinates n x)| ^ (((n : ℝ)+1)/n)))) hR

private theorem dilation_holomorphic (R : ℝ) :
    Differentiable ℂ (fun x : ComplexModel n => R • x) := by
  let L : ComplexModel n →L[ℂ] ComplexModel n := (R : ℂ) • ContinuousLinearMap.id ℂ _
  have he : (fun x : ComplexModel n => R • x) = L := by
    funext x
    change R • x = (R : ℂ) • x
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) R x
  rw [he]
  exact L.differentiable

theorem psh_dilate (hu : IsLocallyBoundedPshOn Ω u) (R : ℝ) :
    IsLocallyBoundedPshOn (dilatedDomain Ω R) (fun x => u (R • x)) :=
  locallyBoundedPsh_comp_holomorphic hu (dilation_holomorphic R).differentiableOn (fun _ hx => hx)

private theorem smooth_dilate (hu : IsSmoothPshOn Ω u) (hc : ContDiff ℝ ∞ u) (R : ℝ) :
    IsSmoothPshOn (dilatedDomain Ω R) (fun x => u (R • x)) :=
  isSmoothPshOn_of_psh (hc.comp (contDiff_id.const_smul R)).contDiffOn
    (psh_dilate (isLocallyBoundedPshOn_of_isSmoothPshOn hu) R).1

private theorem smoothDensity_smul (hc : ContDiff ℝ 2 u) (R : ℝ) (x : ComplexModel n) :
    smoothDensity (fun y => u (R • y)) x = R ^ (2 * n) * smoothDensity u (R • x) := by
  let L : ComplexModel n →L[ℝ] ComplexModel n := R • ContinuousLinearMap.id ℝ _
  have hreal (a b : ComplexModel n) :
      PshLines.realHessian (fun y => u (R • y)) x a b =
        R ^ 2 * PshLines.realHessian u (R • x) a b := by
    have h := PshLines.realHessian_comp_affine hc L 0 x a b
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, zero_add] at h
    rw [h, PshLines.realHessian_eq_fderiv, PshLines.realHessian_eq_fderiv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hcomplex : PshLines.FirstPass.MongeAmpere.complexHessian (fun y => u (R • y)) x =
      (R : ℂ) ^ 2 • PshLines.FirstPass.MongeAmpere.complexHessian u (R • x) := by
    ext i j : 1
    simp only [PshLines.FirstPass.MongeAmpere.complexHessian, hreal, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  unfold smoothDensity
  rw [hcomplex, Matrix.det_smul, Fintype.card_fin, ← pow_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem map_smoothMeasure_dilate (hR : 0 < R) (hu : IsSmoothPshOn Ω u)
    (hc : ContDiff ℝ ∞ u) :
    (smoothMeasure (dilatedDomain Ω R) (fun x => u (R • x)) (smooth_dilate hu hc R)).map
      (fun x => R • x) = smoothMeasure Ω u hu := by
  have hF : Measurable (fun x : ComplexModel n => R • x) :=
    (continuous_id.const_smul R).measurable
  ext1 s hs
  rw [Measure.map_apply hF hs, smoothMeasure, smoothMeasure,
    withDensity_apply _ (hs.preimage hF), withDensity_apply _ hs,
    Measure.restrict_restrict (hs.preimage hF), Measure.restrict_restrict hs]
  simp_rw [smoothDensity_smul (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := lintegral_smul_preimage (volume : Measure (ComplexModel n))
    (hs.inter Ω.isOpen.measurableSet) (fun x => ENNReal.ofReal (smoothDensity u x)) hR
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  rw [hd, preimage_inter] at h
  exact h

/-- Dilation covariance of the Bedford–Taylor measure. Test on a smaller
open set with compact closure, convolve there and pass the smooth change
of variables to the decreasing limit on both domains. -/
theorem map_topMeasure_dilate (hR : 0 < R) (hu : IsLocallyBoundedPshOn Ω u) :
    (topMeasure (psh_dilate hu R)).map (fun x => R • x) = topMeasure hu := by
  let F := fun x : ComplexModel n => R • x
  let e : ComplexModel n ≃ₜ ComplexModel n :=
    Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit
  have hF : Continuous F := continuous_id.const_smul R
  have hEmb : MeasurableEmbedding F := e.toMeasurableEquiv.measurableEmbedding
  apply ambientMeasure_eq_of_smooth_test (U := Ω) _ (topMeasure_compl hu) _
    (fun _ => topMeasure_finite_on_compact hu)
  · intro φ
    obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
    let W : Opens (ComplexModel n) := ⟨V, hVo⟩
    have hrel : RelativelyCompactIn W Ω := ⟨hVc, hVΩ⟩
    have hrel' : RelativelyCompactIn (dilatedDomain W R) (dilatedDomain Ω R) := by
      change IsCompact (closure (e ⁻¹' V)) ∧ closure (e ⁻¹' V) ⊆ e ⁻¹' (Ω : Set _)
      rw [← e.preimage_closure]
      exact ⟨e.isCompact_preimage.mpr hVc, preimage_mono hVΩ⟩
    obtain ⟨r, hr, N, K, hN, hcl, hNK, hK, hKΩ, hball⟩ :=
      exists_open_compact_closedBall_neighborhood hVc Ω.isOpen hVΩ
    let p (j : ℕ) := translationPairing volume (K.indicator u) (explicitRadialKernel r hr j)
    have hp : IsDecreasingApproximation W u p := decreasing_explicitRegularization hu hr
      hN (subset_closure.trans hcl) (hNK.trans hKΩ) hK hKΩ hball
    have hI : Integrable (K.indicator u) volume :=
      integrable_indicator_of_locallyIntegrableOn_isCompact
        (locallyIntegrableOn_of_plurisubharmonicOn_real hu.1) hK hKΩ
    have hc (j : ℕ) : ContDiff ℝ ∞ (p j) :=
      contDiff_translationPairing hI.locallyIntegrable (explicitRadialKernel_hasCompactSupport r hr j)
        (explicitRadialKernel_contDiff r hr j)
    have hq : IsDecreasingApproximation (dilatedDomain W R) (fun x => u (F x))
        (fun j x => p j (F x)) :=
      ⟨fun j => smooth_dilate (hp.1 j) (hc j) R,
        fun x hx => hp.2.1 (F x) hx, fun x hx => hp.2.2 (F x) hx⟩
    have hψ : tsupport (φ ∘ F) ⊆ (dilatedDomain W R : Set _) :=
      (tsupport_comp_subset_preimage φ hF).trans (preimage_mono hφV)
    have h₁ := ((isLocalBedfordTaylorMeasure_top (psh_dilate hu R)).2.2.2 _ hrel').2
      _ hq (φ ∘ F) (φ.continuous.comp hF) (φ.hasCompactSupport.comp_homeomorph e) hψ
    have h₂ := ((isLocalBedfordTaylorMeasure_top hu).2.2.2 _ hrel).2 p hp φ
      φ.continuous φ.hasCompactSupport hφV
    have hEq (j : ℕ) :
        (∫ x, φ (F x) ∂smoothMeasure (dilatedDomain W R) (fun x => p j (F x)) (hq.1 j)) =
          ∫ x, φ x ∂smoothMeasure W (p j) (hp.1 j) := by
      rw [← hEmb.integral_map]
      exact congrArg (fun μ => ∫ x, φ x ∂μ) (map_smoothMeasure_dilate hR (hp.1 j) (hc j))
    exact (hEmb.integral_map φ).trans (tendsto_nhds_unique (h₁.congr hEq) h₂)
  · rw [Measure.map_apply hF.measurable Ω.isOpen.measurableSet.compl]
    exact topMeasure_compl (psh_dilate hu R)
  · intro K hK hKΩ
    rw [Measure.map_apply hF.measurable hK.measurableSet]
    exact topMeasure_finite_on_compact (psh_dilate hu R)
      (e.isCompact_preimage.mpr hK) (preimage_mono hKΩ)

/-- Dilation preserves the bounded Cegrell class, with the boundary
condition taken in the relative topology of the open set. -/
theorem isE0_dilate (hR : 0 < R) (hu : IsE0 Ω u) :
    IsE0 (dilatedDomain Ω R) (fun x => u (R • x)) := by
  let F := fun x : ComplexModel n => R • x
  have hF : Continuous F := continuous_id.const_smul R
  let hv := psh_dilate hu.locallyBoundedPsh R
  obtain ⟨A, hA⟩ := hu.bounded
  refine ⟨hv.1, ⟨A, fun x hx => hA (F x) hx⟩, ?_, ?_⟩
  · intro z hz
    have hz' := hF.frontier_preimage_subset (Ω : Set (ComplexModel n)) hz
    have hmaps : MapsTo F (dilatedDomain Ω R) (Ω : Set _) := fun _ hx => hx
    exact (hu.boundary (F z) hz').comp (hF.continuousWithinAt.tendsto_nhdsWithin hmaps)
  · change topMeasure hv univ < ⊤
    have h := congrArg (fun μ : Measure (ComplexModel n) => μ univ)
      (map_topMeasure_dilate hR hu.locallyBoundedPsh)
    rw [Measure.map_apply hF.measurable MeasurableSet.univ, preimage_univ] at h
    exact h.trans_lt hu.finiteMass

/-- The energy is invariant under simultaneous dilation of the potential
and of its domain, including for discontinuous bounded potentials. -/
theorem boundedEnergy_dilate (hR : 0 < R) (hu : IsE0 Ω u) :
    boundedEnergy (isE0_dilate hR hu) = boundedEnergy hu := by
  let e : ComplexModel n ≃ₜ ComplexModel n :=
    Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit
  have hEmb : MeasurableEmbedding (fun x : ComplexModel n => R • x) :=
    e.toMeasurableEquiv.measurableEmbedding
  have h := hEmb.lintegral_map (μ := topMeasure (psh_dilate hu.locallyBoundedPsh R))
    (fun x => ENNReal.ofReal (-u x))
  rw [map_topMeasure_dilate hR hu.locallyBoundedPsh] at h
  exact h.symm

/-- The critical estimate in a ball of radius `R`, with the energy
normalized as in the manuscript, on continuous E₀ potentials. -/
theorem normalized_domainIntegral_le_of_subset_ball (hn : 0 < n) {C : ℝ}
    (hbound : ∀ {U : Opens (ComplexModel n)}, U ≤ complexUnitBall n →
      ∀ {v : ComplexModel n → ℝ} (hv : IsE0 U v), ContinuousOn v U → boundedEnergy hv ≤ 1 →
        domainIntegral U (n : ℝ) v ≤ ENNReal.ofReal C)
    (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hu : IsE0 Ω u) (hc : ContinuousOn u Ω) (he : 0 < boundedEnergy hu) :
    domainIntegral Ω (paperAlpha n) (fun x => u x / paperNorm n (boundedEnergy hu)) ≤
      ENNReal.ofReal (R ^ (2 * n)) * ENNReal.ofReal C := by
  rw [← domainIntegral_dilate hR, ← boundedEnergy_dilate hR hu]
  apply mul_le_mul_right
  exact normalized_domainIntegral_le hn (hbound (dilatedDomain_le_unitBall hR hΩ))
    (isE0_dilate hR hu) (hc.comp (continuous_id.const_smul R).continuousOn (fun _ hx => hx))
    ((boundedEnergy_dilate hR hu).symm ▸ he)

/-- The same estimate on the entire bounded Cegrell class when the
subdomain bound holds for discontinuous potentials as well. -/
theorem normalized_domainIntegral_le_of_subset_ball' (hn : 0 < n) {C : ℝ}
    (hbound : ∀ {U : Opens (ComplexModel n)}, U ≤ complexUnitBall n →
      ∀ {v : ComplexModel n → ℝ} (hv : IsE0 U v), boundedEnergy hv ≤ 1 →
        domainIntegral U (n : ℝ) v ≤ ENNReal.ofReal C)
    (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hu : IsE0 Ω u) (he : 0 < boundedEnergy hu) :
    domainIntegral Ω (paperAlpha n) (fun x => u x / paperNorm n (boundedEnergy hu)) ≤
      ENNReal.ofReal (R ^ (2 * n)) * ENNReal.ofReal C := by
  rw [← domainIntegral_dilate hR, ← boundedEnergy_dilate hR hu]
  apply mul_le_mul_right
  exact normalized_domainIntegral_le' hn (hbound (dilatedDomain_le_unitBall hR hΩ))
    (isE0_dilate hR hu) ((boundedEnergy_dilate hR hu).symm ▸ he)

end CriticalMT
