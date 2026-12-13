import CriticalMT.DomainMeasure

/-!
# Translation of the full bounded Cegrell class

The enclosing ball need not be centered at the origin. This is the
translation version of the local Bedford–Taylor argument in Dilation.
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


variable (a : ComplexModel n)

def translated (Ω : Opens (ComplexModel n)) (a : ComplexModel n) : Opens (ComplexModel n) :=
  ⟨(fun x => a+x) ⁻¹' (Ω : Set (ComplexModel n)), Ω.isOpen.preimage (continuous_const.add continuous_id)⟩

theorem translated_subset (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) :
    (translated Ω a : Set (ComplexModel n)) ⊆ ball 0 R := by
  intro z hz
  have h : a+z ∈ ball a R := hΩ hz
  simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using h

theorem lintegral_translate {S : Set (ComplexModel n)} (hS : MeasurableSet S)
    (f : ComplexModel n → ℝ≥0∞) :
    (∫⁻ z in (fun z => a+z) ⁻¹' S, f (a+z)) = ∫⁻ z in S, f z :=
  ((measurePreserving_add_left (volume : Measure (ComplexModel n)) a).restrict_preimage hS).lintegral_comp_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding f

theorem psh_translate (hu : IsLocallyBoundedPshOn Ω u) :
    IsLocallyBoundedPshOn (translated Ω a) (fun x => u (a+x)) :=
  locallyBoundedPsh_comp_holomorphic hu
    (show Differentiable ℂ (fun x => a+x) by fun_prop).differentiableOn (fun _ hx => hx)

private theorem smooth_translate (hu : IsSmoothPshOn Ω u) (hc : ContDiff ℝ ∞ u) :
    IsSmoothPshOn (translated Ω a) (fun x => u (a+x)) :=
  isSmoothPshOn_of_psh (hc.comp (contDiff_const.add contDiff_id)).contDiffOn
    (psh_translate a (isLocallyBoundedPshOn_of_isSmoothPshOn hu)).1

private theorem smoothDensity_translate (hc : ContDiff ℝ 2 u) (x : ComplexModel n) :
    smoothDensity (fun y => u (a+y)) x = smoothDensity u (a+x) := by
  have hreal (v w : ComplexModel n) :
      PshLines.realHessian (fun y => u (a+y)) x v w =
        PshLines.realHessian u (a+x) v w := by
    simpa using PshLines.realHessian_comp_affine hc (ContinuousLinearMap.id ℝ _) a x v w
  have hcomplex : PshLines.FirstPass.MongeAmpere.complexHessian (fun y => u (a+y)) x =
      PshLines.FirstPass.MongeAmpere.complexHessian u (a+x) := by
    ext i j : 1
    simp only [PshLines.FirstPass.MongeAmpere.complexHessian, hreal]
  unfold smoothDensity
  rw [hcomplex]

private theorem map_smoothMeasure_translate (hu : IsSmoothPshOn Ω u)
    (hc : ContDiff ℝ ∞ u) :
    (smoothMeasure (translated Ω a) (fun x => u (a+x)) (smooth_translate a hu hc)).map
      (fun x => a+x) = smoothMeasure Ω u hu := by
  have hF : Measurable (fun x : ComplexModel n => a+x) :=
    (continuous_const.add continuous_id).measurable
  ext1 s hs
  rw [Measure.map_apply hF hs, smoothMeasure, smoothMeasure,
    withDensity_apply _ (hs.preimage hF), withDensity_apply _ hs,
    Measure.restrict_restrict (hs.preimage hF), Measure.restrict_restrict hs]
  simp_rw [smoothDensity_translate a (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
  exact lintegral_translate a (hs.inter Ω.isOpen.measurableSet)
    (fun x => ENNReal.ofReal (smoothDensity u x))

/-- Translation covariance of the Bedford–Taylor measure. Test on a smaller
open set with compact closure, convolve there and pass the smooth change
of variables to the decreasing limit on both domains. -/
theorem map_topMeasure_translate (hu : IsLocallyBoundedPshOn Ω u) :
    (topMeasure (psh_translate a hu)).map (fun x => a+x) = topMeasure hu := by
  let F := fun x : ComplexModel n => a+x
  let e : ComplexModel n ≃ₜ ComplexModel n :=
    Homeomorph.addLeft a
  have hF : Continuous F := continuous_const.add continuous_id
  have hEmb : MeasurableEmbedding F := e.toMeasurableEquiv.measurableEmbedding
  apply ambientMeasure_eq_of_smooth_test (U := Ω) _ (topMeasure_compl hu) _
    (fun _ => topMeasure_finite_on_compact hu)
  · intro φ
    obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
    let W : Opens (ComplexModel n) := ⟨V, hVo⟩
    have hrel : RelativelyCompactIn W Ω := ⟨hVc, hVΩ⟩
    have hrel' : RelativelyCompactIn (translated W a) (translated Ω a) := by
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
    have hq : IsDecreasingApproximation (translated W a) (fun x => u (F x))
        (fun j x => p j (F x)) :=
      ⟨fun j => smooth_translate a (hp.1 j) (hc j),
        fun x hx => hp.2.1 (F x) hx, fun x hx => hp.2.2 (F x) hx⟩
    have hψ : tsupport (φ ∘ F) ⊆ (translated W a : Set _) :=
      (tsupport_comp_subset_preimage φ hF).trans (preimage_mono hφV)
    have h₁ := ((isLocalBedfordTaylorMeasure_top (psh_translate a hu)).2.2.2 _ hrel').2
      _ hq (φ ∘ F) (φ.continuous.comp hF) (φ.hasCompactSupport.comp_homeomorph e) hψ
    have h₂ := ((isLocalBedfordTaylorMeasure_top hu).2.2.2 _ hrel).2 p hp φ
      φ.continuous φ.hasCompactSupport hφV
    have hEq (j : ℕ) :
        (∫ x, φ (F x) ∂smoothMeasure (translated W a) (fun x => p j (F x)) (hq.1 j)) =
          ∫ x, φ x ∂smoothMeasure W (p j) (hp.1 j) := by
      rw [← hEmb.integral_map]
      exact congrArg (fun μ => ∫ x, φ x ∂μ) (map_smoothMeasure_translate a (hp.1 j) (hc j))
    exact (hEmb.integral_map φ).trans (tendsto_nhds_unique (h₁.congr hEq) h₂)
  · rw [Measure.map_apply hF.measurable Ω.isOpen.measurableSet.compl]
    exact topMeasure_compl (psh_translate a hu)
  · intro K hK hKΩ
    rw [Measure.map_apply hF.measurable hK.measurableSet]
    exact topMeasure_finite_on_compact (psh_translate a hu)
      (e.isCompact_preimage.mpr hK) (preimage_mono hKΩ)

/-- Translation preserves the bounded Cegrell class, with the boundary
condition taken in the relative topology of the open set. -/
theorem isE0_translate (hu : IsE0 Ω u) :
    IsE0 (translated Ω a) (fun x => u (a+x)) := by
  let F := fun x : ComplexModel n => a+x
  have hF : Continuous F := continuous_const.add continuous_id
  let hv := psh_translate a hu.locallyBoundedPsh
  obtain ⟨A, hA⟩ := hu.bounded
  refine ⟨hv.1, ⟨A, fun x hx => hA (F x) hx⟩, ?_, ?_⟩
  · intro z hz
    have hz' := hF.frontier_preimage_subset (Ω : Set (ComplexModel n)) hz
    have hmaps : MapsTo F (translated Ω a) (Ω : Set _) := fun _ hx => hx
    exact (hu.boundary (F z) hz').comp (hF.continuousWithinAt.tendsto_nhdsWithin hmaps)
  · change topMeasure hv univ < ⊤
    have h := congrArg (fun μ : Measure (ComplexModel n) => μ univ)
      (map_topMeasure_translate a hu.locallyBoundedPsh)
    rw [Measure.map_apply hF.measurable MeasurableSet.univ, preimage_univ] at h
    exact h.trans_lt hu.finiteMass

/-- The energy is invariant under simultaneous translation of the potential
and of its domain, including for discontinuous bounded potentials. -/
theorem boundedEnergy_translate (hu : IsE0 Ω u) :
    boundedEnergy (isE0_translate a hu) = boundedEnergy hu := by
  let e : ComplexModel n ≃ₜ ComplexModel n :=
    Homeomorph.addLeft a
  have hEmb : MeasurableEmbedding (fun x : ComplexModel n => a+x) :=
    e.toMeasurableEquiv.measurableEmbedding
  have h := hEmb.lintegral_map (μ := topMeasure (psh_translate a hu.locallyBoundedPsh))
    (fun x => ENNReal.ofReal (-u x))
  rw [map_topMeasure_translate a hu.locallyBoundedPsh] at h
  exact h.symm


open KEBall.MoserTrudinger

theorem origin_bound (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) :
    (Ω : Set (ComplexModel n)) ⊆ ball 0 (R + ‖a‖) := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  exact (norm_le_norm_sub_add x a).trans_lt (add_lt_add_left
    (by simpa only [mem_ball, dist_eq_norm] using hΩ hx : ‖x-a‖ < R) _)

theorem critical_any_center (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    (hu : IsE0 Ω u) (hne : ∃ z ∈ Ω, u z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (paperAlpha n *
        |u z / paperNorm n (boundedEnergy hu)| ^ (((n:ℝ)+1)/n))) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  obtain ⟨x,hx,hne⟩ := hne
  have hm : a+(-a+x) ∈ Ω := by simpa using hx
  have h := critical_domain hn hR (translated_subset a hΩ) (isE0_translate a hu)
    ⟨-a+x,hm,by simpa using hne⟩
  rw [boundedEnergy_translate] at h
  rw [← lintegral_translate a Ω.isOpen.measurableSet]
  exact h

theorem critical_E1_any_center (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    {v : ComplexModel n → EReal} (hv : IsE1 Ω v) (hne : ∃ z ∈ Ω, v z ≠ 0) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      paperWeight n (∫⁻ x, (-v x).toENNReal ∂domainMA hv) (v z) ∂volume) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  obtain ⟨p⟩ := hv.2
  let q : E1Approximation (translated Ω a) (fun z => v (a+z)) :=
    ⟨fun j z => p.term j (a+z), fun j => isE0_translate a (p.term_mem j),
      fun z hz => p.antitone (a+z) hz, fun z hz => p.pointwise (a+z) hz,
      (iSup_congr fun j => boundedEnergy_translate a (p.term_mem j)).trans_lt p.energyBound⟩
  obtain ⟨x,hx,hne⟩ := hne
  have hm : a+(-a+x) ∈ Ω := by simpa using hx
  have h := critical_domain_E1_paper hn hR (translated_subset a hΩ) q
    ⟨-a+x,hm,by simpa using hne⟩
  have he : (⨆ j, boundedEnergy (q.term_mem j)) = ⨆ j, boundedEnergy (p.term_mem j) :=
    iSup_congr fun j => boundedEnergy_translate a (p.term_mem j)
  rw [he] at h
  rw [← domainEnergy_eq_integral hn (origin_bound a hΩ) hv,
    domainEnergy_eq_iSup hn (origin_bound a hΩ) p, ← lintegral_translate a Ω.isOpen.measurableSet]
  exact h

theorem sublevel_any_center (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    {v : ComplexModel n → EReal} {M s : ℝ}
    (hM : 0 < M) (p : MassApproximation Ω v M) (hs : 0 < s) :
    volume {x ∈ Ω | v x < ((-s : ℝ) : EReal)} ≤ volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (harmonicConstant n - 2 * Real.pi * n * s / M ^ (1 / (n:ℝ)))) := by
  let q : MassApproximation (translated Ω a) (fun z => v (a+z)) M :=
    ⟨fun j z => p.term j (a+z), fun j => isE0_translate a (p.mem j),
      fun z hz => p.antitone (a+z) hz, fun z hz => p.pointwise (a+z) hz, by
        intro j
        have hm := congrArg (fun μ : Measure (ComplexModel n) => μ univ)
          (map_topMeasure_translate a (p.mem j).locallyBoundedPsh)
        rw [Measure.map_apply (show Measurable (fun x => a+x) from
          (MeasurableEquiv.addLeft a).measurable) MeasurableSet.univ,
          preimage_univ] at hm
        exact hm.trans_le (p.mass j)⟩
  have h := sublevel_volume hn hR (translated_subset a hΩ) hM q hs
  rw [← measure_preimage_add (volume : Measure (ComplexModel n)) a]
  exact h

end CriticalMT
