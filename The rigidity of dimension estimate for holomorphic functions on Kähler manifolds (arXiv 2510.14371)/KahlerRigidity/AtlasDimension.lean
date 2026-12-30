import KahlerRigidity.ChartDimension
import KahlerRigidity.LiuAtlas

/-!
# Real dimension from compatibility of the two atlases

Only the real smoothness of one forward chart is used here. No
curvature, completeness or dimension threshold is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

variable [ChartedSpace (Fin n → ℂ) X]

theorem real_dimension_of_atlas (ha : K.AtlasCompatible n) (x : X) : m = 2*n := by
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
  have hd : ContDiffAt ℝ ∞ F (d x) := contMDiffAt_iff_contDiffAt.mp (hc.comp _ hi)
  have h := ChartDimension.dimension_eq F h₀ (hd.of_le (by simp))
  rw [finrank_euclideanSpace, Module.finrank_pi_fintype] at h
  simpa [Complex.finrank_real_complex,mul_comm] using h

end KahlerRigidity.Liu.ParallelComplexStructure
