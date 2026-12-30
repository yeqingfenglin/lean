import KahlerRigidity.NullSpan
import Mathlib.Analysis.Calculus.Implicit

/-!
# Injectivity of the real differential of a submersive complex chart

In implicit function coordinates the local fibres are open in the kernel.
A chart has singleton fibres, forcing the kernel to vanish without a
separate dimension computation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 m)
local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private theorem injective_derivative_of_submersive_chart
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : OpenPartialHomeomorph V W) (a : V) (ha : a ∈ e.source)
    (hd : ContDiffAt ℝ ∞ e a) (hs : Function.Surjective (fderiv ℝ e a)) :
    Function.Injective (fderiv ℝ e a) := by
  let L := fderiv ℝ e a
  have hL : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have h : HasStrictFDerivAt e L a := hd.hasStrictFDerivAt (by simp)
  let f := h.implicitToOpenPartialHomeomorph e L hL
  have h₀ : (e a, (0 : L.ker)) ∈ f.target := h.mem_implicitToOpenPartialHomeomorph_target hL
  have he : f a = (e a,0) := h.implicitToOpenPartialHomeomorph_self hL
  have hf : f.symm (e a,0) = a := by
    rw [← he,f.left_inv (h.mem_implicitToOpenPartialHomeomorph_source hL)]
  have hz : ∀ᶠ z : W × L.ker in 𝓝 (e a,0), z.1 = e a → z.2 = 0 := by
    have hn : e.source ∈ 𝓝 (f.symm (e a,0)) := by rw [hf]; exact e.open_source.mem_nhds ha
    filter_upwards [f.open_target.mem_nhds h₀,(f.symm.continuousAt h₀).preimage_mem_nhds hn]
      with z hzt hzs hz
    have hze : e (f.symm z) = e a := (congrArg Prod.fst (f.right_inv hzt)).trans hz
    have hy : f.symm z = a := e.injOn hzs ha hze
    have hy' := f.right_inv hzt
    rw [hy,he] at hy'
    exact congrArg Prod.snd hy'.symm
  change Function.Injective L.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  let w : L.ker := ⟨v,hv⟩
  have ht : Tendsto (fun t : ℝ => (e a,t • w)) (𝓝[≠] 0) (𝓝 (e a,0)) := by
    have hcont : Continuous (fun t : ℝ => (e a,t • w)) := continuous_const.prodMk
      (continuous_id.smul continuous_const)
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨t,hz',hne⟩ := ((ht.eventually hz).and self_mem_nhdsWithin).exists
  have htw : t • w = 0 := hz' rfl
  have hw := (smul_eq_zero.mp htw).resolve_left hne
  exact congrArg Subtype.val hw

variable [ChartedSpace (Fin n → ℂ) X]

/-- For a smooth complex chart, a surjective differential is invertible. -/
theorem injective_chart_of_surjective (ha : K.AtlasCompatible n) (x : X)
    (hs : Function.Surjective (mvfderiv I₀ (chartAt Cₙ x) x)) :
    Function.Injective (mvfderiv I₀ (chartAt Cₙ x) x) := by
  let c := chartAt Cₙ x
  let d := extChartAt I₀ x
  let F := (chartAt E x).symm.trans c
  have h₁ : d.symm (d x) = x := extChartAt_to_inv x
  have h₀ : d x ∈ F.source := by
    refine ⟨(chartAt E x).map_source (mem_chart_source E x),?_⟩
    change d.symm (d x) ∈ c.source
    rw [h₁]
    exact mem_chart_source _ _
  have hc : ContMDiffAt I₀ 𝓘(ℝ,Cₙ) ∞ c (d.symm (d x)) := by
    rw [h₁]
    exact (ha x).1
  have hi : ContMDiffAt I₀ I₀ ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := I₀) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have hid : mfderiv I₀ I₀ d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := I₀) (x := x))
  have hd : ContDiffAt ℝ ∞ F (d x) := contMDiffAt_iff_contDiffAt.mp (hc.comp _ hi)
  have he := mfderiv_comp (d x) (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [hid,ContinuousLinearMap.comp_id,mfderiv_eq_fderiv] at he
  have he' : fderiv ℝ F (d x) = (show E →L[ℝ] Cₙ from mvfderiv I₀ c x) := by
    change fderiv ℝ F (d x) = (show E →L[ℝ] Cₙ from mvfderiv I₀ c (d.symm (d x))) at he
    rwa [h₁] at he
  have hs' : Function.Surjective (fderiv ℝ F (d x)) := by rw [he']; exact hs
  have h := injective_derivative_of_submersive_chart F _ h₀ hd hs'
  rw [he'] at h
  exact h

end KahlerRigidity.Liu.ParallelComplexStructure
