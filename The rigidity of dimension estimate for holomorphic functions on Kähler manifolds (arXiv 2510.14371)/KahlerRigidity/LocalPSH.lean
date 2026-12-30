import KahlerRigidity.LocalPSHBounds
import KahlerRigidity.LocalPSHConvolution

/-!
# Local smoothing of strictly plurisubharmonic viscosity potentials

On a compact subchart, reserve a small positive multiple of the squared
coordinate norm. The remaining continuous function still has strict
viscosity inequalities. Smooth it by convolution, obtaining a nonnegative
Levi form on the smaller chart, and restore the quadratic. This gives one
strict lower bound independent of the approximation tolerance.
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

open PshLines LocalPSH

theorem localSmoothable_of_strictViscosity
    (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X) {V : X → ℝ}
    (hV : Continuous V) (h : K.StrictViscosity V) : K.LocalSmoothable V := by
  intro x
  obtain ⟨ε,hε,ht⟩ := h x
  let c := chartAt E x
  have hc : c ∈ atlas E X := chart_mem_atlas _ _
  have hx : x ∈ c.source := mem_chart_source _ _
  have hx' := c.map_source hx
  have hcy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.continuousAt_symm hx').tendsto
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds hx') (hcy.eventually ht))
  have htar : closedBall (c x) r ⊆ c.target := fun _ hz => (hsub hz).1
  let S := c.symm '' closedBall (c x) r
  have hs : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono htar)
  have hsc : S ⊆ c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (htar hz)
  obtain ⟨b,B,hb,hB,hbounds⟩ := K.localChart_bounds ha hi hc hs hsc
  let α := ε / B / 2
  have hα : 0 < α := by unfold α; positivity
  have hgap : α * B < ε := by
    unfold α
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hB.ne']
    exact half_lt_self hε
  let u := fun z => V (c.symm z) - α * quadratic z
  have hu : ContinuousOn u (closedBall (c x) r) :=
    (hV.comp_continuousOn (c.continuousOn_symm.mono htar)).sub
      (continuousOn_const.mul quadratic_smooth.continuous.continuousOn)
  have hu' : StrictOn u (ball (c x) r) := by
    refine K.localChart_strict ha hi hc (ball_subset_closedBall.trans htar) hα hgap ?_ ?_
    · intro y hy v
      exact (hbounds y (image_mono ball_subset_closedBall hy) v).2
    · rintro _ ⟨z,hz,rfl⟩
      exact (hsub (ball_subset_closedBall hz)).2
  let W := c.source ∩ c ⁻¹' ball (c x) (r/4)
  have hW : IsOpen W := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  refine ⟨W,hW,⟨hx,mem_ball_self (by positivity)⟩,α*b,mul_pos hα hb,?_⟩
  intro δ hδ
  obtain ⟨F,hF,happrox⟩ := smooth_on_ball hr hu hu' hδ
  let H := F + α • quadratic
  have hq : ContDiff ℝ ∞ (α • quadratic (n:=n)) := contDiff_const.smul quadratic_smooth
  have hH : ContDiff ℝ ∞ H := hF.add hq
  refine ⟨H ∘ c,fun y hy => (hH.contMDiff.contMDiffAt.comp y
    (K.localChart_differential ha hc hy.1).1).contMDiffWithinAt,?_⟩
  intro y hy
  obtain ⟨he,hl⟩ := happrox (c y) hy.2
  constructor
  · unfold u at he
    rw [c.left_inv hy.1] at he
    change |F (c y) + α * quadratic (c y) - V y| < δ
    rwa [show F (c y) + α * quadratic (c y) - V y =
      F (c y) - (V y - α * quadratic (c y)) by ring]
  · intro v
    have hyS : y ∈ S := ⟨c y,mem_closedBall.mpr (by
      linarith [mem_ball.mp hy.2]),c.left_inv hy.1⟩
    have hlow := (hbounds y hyS v).1
    rw [K.planeTrace_coordinates ha hc hy.1 quadratic_smooth] at hlow
    rw [K.planeTrace_coordinates ha hc hy.1 hH]
    unfold H
    rw [leviForm_add (hF.of_le two_le_infty).contDiffAt (hq.of_le two_le_infty).contDiffAt,
      leviForm_smul (quadratic_smooth.of_le two_le_infty).contDiffAt]
    linarith only [mul_le_mul_of_nonneg_left hlow hα.le,hl (mvfderiv Iᵣ c y v)]

end KahlerRigidity.Liu.ParallelComplexStructure
