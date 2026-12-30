import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import KahlerRigidity.AtlasInverseLimit
import KahlerRigidity.Ascoli
import KahlerRigidity.Manifold

/-!
# Local uniform limits of holomorphic functions on a charted manifold
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter
open scoped Topology Manifold

namespace KahlerRigidity.AtlasInverse

open private holomorphic_limit from KahlerRigidity.AtlasInverseLimit

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "E" => Fin n → ℂ
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "JC" => 𝓘(ℂ, ℂ)

theorem holomorphic_of_limit {F : ℕ → X → ℂ} {f : X → ℂ}
    (hF : ∀ i, F i ∈ holomorphicAlgebra n)
    (h : TendstoLocallyUniformlyOn F f atTop univ) : f ∈ holomorphicAlgebra n := by
  change MDifferentiable Iₙ JC f
  intro x
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : e x ∈ e.target := e.map_source hx
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds he)
  have hsub : closedBall (e x) (r/2) ⊆ e.target :=
    (closedBall_subset_ball (by linarith : r/2 < r)).trans hball
  apply (mdifferentiableAt_iff_source_of_mem_source hx).mpr
  suffices DifferentiableAt ℂ (f ∘ e.symm) (e x) from this.mdifferentiableAt.mdifferentiableWithinAt
  apply holomorphic_limit (show 0 < r/2 by positivity)
  intro ε hε
  have hk := (isCompact_closedBall (e x) (r/2)).image_of_continuousOn
    (e.continuousOn_symm.mono hsub)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    (h.mono (subset_univ _))
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  refine ⟨F i ∘ e.symm,fun z hz => ?_,fun z hz => ?_⟩
  · have hm : MDifferentiable Iₙ JC (F i) := hF i
    have hd := mdifferentiableAt_atlas_symm (I:=Iₙ) (e:=e) (chart_mem_atlas _ _)
      (hsub (ball_subset_closedBall hz))
    exact ((hm _).comp z hd).differentiableAt.differentiableWithinAt
  · have hl := hi (e.symm z) (mem_image_of_mem _ (ball_subset_closedBall hz))
    exact (dist_comm _ _).trans_le hl.le

end KahlerRigidity.AtlasInverse
