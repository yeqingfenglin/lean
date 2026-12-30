import KahlerRigidity.LocalPSHDerivative
import KahlerRigidity.LocalPSHBarrier
import KahlerRigidity.LiuLocalMetric

/-!
# Radial metric comparison in complex coordinates

Differentiability of the inverse at the center suffices for a radial
comparison. We use the two local distance estimates for a real chart
and bound the change of coordinates by its first order expansion.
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

open ParallelTranslation LocalPSH PshLines


open Manifold
open scoped ENNReal NNReal

private theorem realChart_inverse_control
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 p,
      dist y p ≤ C * dist (extChartAt Iᵣ p y) (extChartAt Iᵣ p p) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace Iᵣ : X → Type _) :=
    ⟨⟨g.inner,g.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  obtain ⟨C,hC,h⟩ := eventually_riemannianEDist_le_edist_extChartAt Iᵣ p
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [h] with y hy
  let c := extChartAt Iᵣ p
  have he : g.edist p y ≤ (C : ℝ≥0∞) * EDist.edist (c p) (c y) := hy
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (edist_ne_top _ _)) he
  rw [edist_dist,ENNReal.toReal_mul,ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.coe_toReal,← hd,dist_comm (c p),dist_comm p] at ht
  exact ht

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem pole_chart_control (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    let c := chartAt E p
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝 p,
      A⁻¹ * dist y p ^ 2 ≤ quadratic (c y - c p) ∧
      quadratic (c y - c p) ≤ A * dist y p ^ 2 := by
  intro c
  let e := euclidean n
  let d := extChartAt Iᵣ p
  let F := d ∘ c.symm ∘ e.symm
  have hp : p ∈ c.source := mem_chart_source _ _
  have hd' : MDifferentiableAt Iᵣ Iᵣ d (c.symm (c p)) := by
    rw [c.left_inv hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hF : DifferentiableAt ℝ F (e (c p)) := by
    have h₁ : MDifferentiableAt J₀ Iᵣ c.symm (e.symm (e (c p))) := by
      rw [e.symm_apply_apply]
      exact hi p
    have h₂ : MDifferentiableAt Iᵣ Iᵣ d ((c.symm ∘ e.symm) (e (c p))) := by
      rw [Function.comp_apply,e.symm_apply_apply]
      exact hd'
    exact (h₂.comp _ (h₁.comp _ (e.symm.toContinuousLinearMap.restrictScalars ℝ
      |>.differentiableAt.mdifferentiableAt))).differentiableAt
  obtain ⟨B,hB,hbound⟩ := hF.isBigO_sub.exists_nonneg
  obtain ⟨C,hC,hc⟩ := realChart_inverse_control hd p
  have hsc : ContMDiffAt Iᵣ J₀ ∞ c p := (ha p).1
  have hse : ContMDiffAt Iᵣ 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ (e ∘ c) p :=
    (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp p hsc
  obtain ⟨L,hL,hl⟩ := smooth_control hd p hse
  let A := (C*B)^2 + L^2 + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [hc,hl,c.open_source.mem_nhds hp,
    hse.continuousAt.eventually hbound.bound] with y hy hy' hyc h
  change ‖F (e (c y)) - F (e (c p))‖ ≤ B * ‖e (c y) - e (c p)‖ at h
  simp only [F,Function.comp_apply,e.symm_apply_apply,c.left_inv hyc,c.left_inv hp] at h
  rw [← map_sub,← dist_eq_norm_sub] at h
  change dist y p ≤ C * dist (d y) (d p) at hy
  have hm : dist y p ≤ C * B * ‖e (c y - c p)‖ := by
    rw [mul_assoc]
    exact hy.trans (mul_le_mul_of_nonneg_left h hC)
  change dist (e (c y)) (e (c p)) ≤ L * dist p y at hy'
  rw [dist_eq_norm_sub,← map_sub,dist_comm] at hy'
  change A⁻¹ * dist y p ^ 2 ≤ ‖e (c y - c p)‖^2 ∧ ‖e (c y - c p)‖^2 ≤ A * dist y p ^ 2
  constructor
  · rw [inv_mul_le_iff₀ hA]
    apply (pow_le_pow_left₀ dist_nonneg hm 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by unfold A; nlinarith [sq_nonneg L]) (sq_nonneg _)
  · apply (pow_le_pow_left₀ (norm_nonneg _) hy' 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by unfold A; nlinarith [sq_nonneg (C*B)]) (sq_nonneg _)

end KahlerRigidity.Liu.ParallelComplexStructure
