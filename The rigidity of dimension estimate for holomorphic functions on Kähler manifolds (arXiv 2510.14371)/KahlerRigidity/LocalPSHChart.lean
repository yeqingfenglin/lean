import KahlerRigidity.LocalPSHBasic
import KahlerRigidity.HolomorphicFlowAtlas
import Mathlib.Analysis.RCLike.Extend

/-!
# Geometry of a holomorphic coordinate chart

The compatibility and inverse differential assumed at chart centers hold
on the full chart source by holomorphic change of coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "J₀" => 𝓘(ℝ, Fin n → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin n → ℂ)
local notation "TX" => TangentSpace (𝓡 m)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ParallelTranslation

variable {c : OpenPartialHomeomorph X (Fin n → ℂ)} {y : X}

theorem localChart_differential (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source) :
    ContMDiffAt Iᵣ J₀ ∞ c y ∧
      ∀ v, mvfderiv Iᵣ c y (K.J y v) = Complex.I • mvfderiv Iᵣ c y v := by
  have h (i : Fin n) : ContMDiffAt Iᵣ 𝓘(ℝ, ℂ) ∞ (fun z => c z i) y ∧
      ∀ v, mvfderiv Iᵣ (fun z => c z i) y (K.J y v) =
        Complex.I * mvfderiv Iᵣ (fun z => c z i) y v := by
    have hd : MDifferentiableOn J₁ 𝓘(ℂ, ℂ) (fun z => c z i) c.source := by
      intro z hz
      let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact (L.differentiableAt.mdifferentiableAt.comp z
        (mdifferentiableAt_atlas (I:=J₁) (e:=c) hc hz)).mdifferentiableWithinAt
    obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha c.open_source hd
    exact ⟨hs.contMDiffAt (c.open_source.mem_nhds hy),hl y hy⟩
  have hs : ContMDiffAt Iᵣ J₀ ∞ c y := contMDiffAt_pi_space.mpr (fun i => (h i).1)
  refine ⟨hs,?_⟩
  intro w
  funext i
  let L : E →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have he (v : TX y) : mvfderiv Iᵣ (fun z => c z i) y v = mvfderiv Iᵣ c y v i := by
    change mvfderiv Iᵣ (L ∘ c) y v = _
    unfold mvfderiv
    rw [mfderiv_comp y L.differentiableAt.mdifferentiableAt (hs.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl
  have hi := (h i).2 w
  rw [he,he] at hi
  exact hi

theorem localChart_bijective (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source) :
    Function.Bijective (mvfderiv Iᵣ c y) := by
  let d := chartAt E y
  have hy' : y ∈ d.source := mem_chart_source _ _
  have hs := c.map_source hy
  have he := c.left_inv hy
  have hds : c.symm (c y) ∈ d.source := by rwa [he]
  have hF : DifferentiableAt ℂ (d ∘ c.symm) (c y) :=
    ((mdifferentiableAt_atlas (I:=J₁) (e:=d) (chart_mem_atlas _ _) hds).comp (c y)
      (mdifferentiableAt_atlas_symm (I:=J₁) (e:=c) hc hs)).differentiableAt
  have hd : MDifferentiableAt J₀ Iᵣ d.symm ((d ∘ c.symm) (c y)) := by
    rw [Function.comp_apply,he]
    exact hi y
  have heq : c.symm =ᶠ[𝓝 (c y)] d.symm ∘ (d ∘ c.symm) := by
    filter_upwards [(c.continuousAt_symm hs).preimage_mem_nhds
      (d.open_source.mem_nhds hds)] with z hz using (d.left_inv hz).symm
  have hinv : MDifferentiableAt J₀ Iᵣ c.symm (c y) :=
    (hd.comp (c y) (hF.restrictScalars ℝ).mdifferentiableAt).congr_of_eventuallyEq heq
  have h := (K.localChart_differential ha hc hy).1.mdifferentiableAt (by simp)
  have h' : MDifferentiableAt Iᵣ J₀ c (c.symm (c y)) := by rwa [he]
  have hright : (c ∘ c.symm) =ᶠ[𝓝 (c y)] id := by
    filter_upwards [c.open_target.mem_nhds hs] with z hz using c.right_inv hz
  have hleft : (c.symm ∘ c) =ᶠ[𝓝 y] id := by
    filter_upwards [c.open_source.mem_nhds hy] with z hz using c.left_inv hz
  have hr := hright.mfderiv_eq (I := J₀) (I' := J₀)
  have hl := hleft.mfderiv_eq (I := Iᵣ) (I' := Iᵣ)
  rw [mfderiv_comp (c y) h' hinv,mfderiv_id,he] at hr
  rw [mfderiv_comp y hinv h,mfderiv_id] at hl
  have hli : Function.LeftInverse (mfderiv J₀ Iᵣ c.symm (c y)) (mvfderiv Iᵣ c y) :=
    fun w => congrArg (fun L => L w) hl
  exact ⟨hli.injective,fun w => ⟨_,congrArg (fun L => L w) hr⟩⟩

theorem localChart_pluriharmonic (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source)
    {F : E → ℂ} (hF : Differentiable ℂ F) (v : TX y) :
    K.planeTrace (fun z => (F (c z)).re) y v = 0 := by
  have h : MDifferentiableOn J₁ 𝓘(ℂ, ℂ) (F ∘ c) c.source := fun z hz =>
    ((hF _).mdifferentiableAt.comp z
      (mdifferentiableAt_atlas (I:=J₁) (e:=c) hc hz)).mdifferentiableWithinAt
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha c.open_source h
  obtain ⟨hu,hv⟩ := smooth_parts_on hs
  exact (K.hessian_pair_on c.open_source hu hv
    (K.isCR_of_mvfderiv_on c.open_source hs hl) hy v).1

theorem localChart_linear (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source) (L : E →L[ℝ] ℝ) (v : TX y) :
    K.planeTrace (L ∘ c) y v = 0 := by
  let F : E →L[ℂ] ℂ := StrongDual.extendRCLike L
  have he : (fun z => (F (c z)).re) = L ∘ c :=
    funext fun z => StrongDual.re_extendRCLike_apply (𝕜:=ℂ) L (c z)
  rw [← he]
  exact K.localChart_pluriharmonic ha hc hy F.differentiable v

end KahlerRigidity.Liu.ParallelComplexStructure
