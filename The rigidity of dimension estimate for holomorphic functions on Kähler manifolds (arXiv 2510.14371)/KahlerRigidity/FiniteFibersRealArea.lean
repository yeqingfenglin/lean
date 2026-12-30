import KahlerRigidity.FiniteFibersRealJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Area of measurable injective pieces in a real chart

Use the Riemannian volume density and the real change-of-variables
formula. No inverse complex chart need be smooth in the real atlas.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ENNReal Function

local notation "V" => EuclideanSpace ℝ (Fin m)
variable [MeasurableSpace X] [BorelSpace X]

private theorem param_integral (g : RiemannianMetric m X)
    (c : OpenPartialHomeomorph V X)
    (hc : ContMDiffOn Iᵣ Iᵣ ∞ c c.source)
    (hi : ContMDiffOn Iᵣ Iᵣ ∞ c.symm c.target)
    {G : X → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y in c.target, G y ∂g.volumeMeasure) =
      ∫⁻ x in c.source, ENNReal.ofReal (g.pullbackVolumeDensity c x) * G (c x) := by
  have hmap := g.map_restrict_volumeMeasure_symm c hc hi
  have hm : AEMeasurable (G ∘ c) ((g.volumeMeasure.restrict c.target).map c.symm) := by
    rw [hmap]
    exact hG.comp_aemeasurable (c.continuousOn.aemeasurable c.open_source.measurableSet)
  have h := lintegral_map' hm (c.symm.continuousOn.aemeasurable c.open_target.measurableSet)
  have hd : c.MDifferentiable Iᵣ Iᵣ :=
    ⟨hc.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩
  have hρ : ContinuousOn (g.pullbackVolumeDensity c) c.source :=
    fun x hx => (g.contDiffAt_pullbackVolumeDensity
      (hc.contMDiffAt (c.open_source.mem_nhds hx)) (hd.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  rw [hmap,restrict_withDensity c.open_source.measurableSet] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact setLIntegral_congr_fun c.open_target.measurableSet fun y hy => by
      rw [Function.comp_apply,c.right_inv hy]
  · exact lintegral_withDensity_eq_lintegral_mul₀
      ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
        c.open_source.measurableSet)
      (hG.comp_aemeasurable (c.continuousOn.aemeasurable c.open_source.measurableSet))

theorem real_area_patch [PolishSpace X] (hf : HolomorphicTuple K F) (e : Fin m ≃ Idx)
    (c : OpenPartialHomeomorph V X)
    (hc : ContMDiffOn Iᵣ Iᵣ ∞ c c.source)
    (hi : ContMDiffOn Iᵣ Iᵣ ∞ c.symm c.target)
    {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ c.target)
    (hinj : InjOn F s) :
    (∫⁻ y in s, ENNReal.ofReal (Real.sqrt (jacSq D F y)) ∂g.volumeMeasure) =
      volume ((realCoords e ∘ F) '' s) := by
  let J (y) := ENNReal.ofReal (Real.sqrt (jacSq D F y))
  let v := c.source ∩ c ⁻¹' s
  let P := realCoords e ∘ F ∘ c
  have hJ : Measurable J :=
    ((jacSq_smooth K hf).continuous.sqrt).measurable.ennreal_ofReal
  have hv : MeasurableSet v := by
    rw [show v = c.symm '' s from ?_]
    · exact hs.image_of_continuousOn_injOn (c.symm.continuousOn.mono hsub)
        (c.symm.injOn.mono hsub)
    ext x
    constructor
    · exact fun hx => ⟨c x,hx.2,c.left_inv hx.1⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨c.map_target (hsub hy),by rw [mem_preimage,c.right_inv (hsub hy)]; exact hy⟩
  have he : P '' v = (realCoords e ∘ F) '' s := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c x,hx.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨c.symm y,⟨c.map_target (hsub hy),?_⟩,?_⟩
      · rw [mem_preimage,c.right_inv (hsub hy)]; exact hy
      · simp only [P,Function.comp_apply,c.right_inv (hsub hy)]
  have hin : InjOn P v := by
    intro x hx y hy hxy
    exact c.injOn hx.1 hy.1 (hinj hx.2 hy.2 ((realCoords e).injective hxy))
  have hp (x) (hx : x ∈ c.source) : MDifferentiableAt Iᵣ Iᵣ c x :=
    (hc.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hF : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hf j).1
  have hder (x) (hx : x ∈ v) : HasFDerivWithinAt P (fderiv ℝ P x) v x := by
    have hd : MDifferentiableAt Iᵣ Iᵣ P x :=
      (realCoords e).differentiableAt.mdifferentiableAt.comp x
        (((hF _).mdifferentiableAt (by simp)).comp x (hp x hx.1))
    exact hd.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have h := param_integral g c hc hi (hJ.indicator hs)
  rw [lintegral_indicator hs,Measure.restrict_restrict hs,inter_eq_left.mpr hsub] at h
  have h' := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hv hder hin (fun _ => 1)
  simp only [lintegral_one,mul_one,he,Measure.restrict_apply_univ] at h'
  change (∫⁻ y in s, J y ∂g.volumeMeasure) = _
  rw [h',h]
  have hv' : v ∩ c.source = v := inter_eq_left.mpr inter_subset_left
  rw [← hv',← Measure.restrict_restrict hv,← lintegral_indicator hv]
  refine setLIntegral_congr_fun c.open_source.measurableSet fun x hx => ?_
  by_cases hxs : c x ∈ s
  · rw [indicator_of_mem hxs,indicator_of_mem (show x ∈ v from ⟨hx,hxs⟩)]
    unfold P J
    rw [jacSq_param K hf e (hp x hx),ENNReal.ofReal_mul (show 0 ≤ g.pullbackVolumeDensity c x from Real.sqrt_nonneg _)]
  · rw [indicator_of_notMem hxs,indicator_of_notMem (show x ∉ v from fun h => hxs h.2),mul_zero]

/-- Area of any measurable set on which the tuple is injective. -/
theorem real_area [PolishSpace X] (hf : HolomorphicTuple K F) (e : Fin m ≃ Idx)
    {s : Set X} (hs : MeasurableSet s) (hinj : InjOn F s) :
    (∫⁻ y in s, ENNReal.ofReal (Real.sqrt (jacSq D F y)) ∂g.volumeMeasure) =
      volume ((realCoords e ∘ F) '' s) := by
  classical
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨p,hp⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    (fun x => (chartAt V x).source) (fun _ => (chartAt V _).open_source)
    (fun y _ => mem_iUnion.mpr ⟨y,mem_chart_source _ _⟩)
  let U (i : ℕ) := s ∩ (chartAt V (p i)).source
  let W := disjointed U
  let G := realCoords e ∘ F
  have hW (i) : W i ⊆ U i := disjointed_le _ _
  have hsub (i) : W i ⊆ s := (hW i).trans inter_subset_left
  have hc : ⋃ i, W i = s := by
    rw [show W = disjointed U from rfl,iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) ?_
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hp hy)
    exact mem_iUnion.mpr ⟨i,hy,hi⟩
  have hm (i) : MeasurableSet (W i) := MeasurableSet.disjointed
    (fun j => hs.inter (chartAt V (p j)).open_source.measurableSet) i
  have hdis : Pairwise (Disjoint on W) := disjoint_disjointed U
  have hgi : InjOn G s :=
    fun _ hu _ hv he => hinj hu hv ((realCoords e).injective he)
  have hf' : Continuous G :=
    (realCoords e).continuous.comp (continuous_pi fun i => (hf i).1.continuous)
  have hgm (i) : MeasurableSet (G '' W i) :=
    (hm i).image_of_continuousOn_injOn hf'.continuousOn (hgi.mono (hsub i))
  have hgd : Pairwise (Disjoint on fun i => G '' W i) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    exact disjoint_left.mp (hdis hij) hy ((hgi (hsub j hz) (hsub i hy) he) ▸ hz)
  rw [← hc,Set.image_iUnion,lintegral_iUnion hm hdis,measure_iUnion hgd hgm]
  refine tsum_congr fun i => ?_
  exact real_area_patch K hf e (chartAt V (p i)).symm contMDiffOn_chart_symm
    contMDiffOn_chart (hm i) ((hW i).trans inter_subset_right) (hinj.mono (hsub i))

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
