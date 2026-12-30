import KahlerRigidity.RealInverseOscillation
import KahlerRigidity.RealInverseGrowth
import KahlerRigidity.HolomorphicFlowAtlas

/-!
# Real smoothness of inverse holomorphic charts

For a compatible Kähler atlas in matching dimensions the forward chart
has invertible real differential at every point. No smoothness of the
inverse is assumed. We apply inverse oscillation decay to the transition
from any real chart to the given holomorphic coordinates. A kernel
direction would have quadratic growth, contradicting that decay. The
smooth inverse function theorem then gives the assertion on the entire
target of every holomorphic coordinate chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.Liu.ParallelComplexStructure

open PoincareMT PoincareMT.RiemannianMetric KahlerRigidity.RealInverse
open scoped Manifold Bundle

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

local notation "IR" => (𝓡 m)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "E" => (Fin n → ℂ)
local notation "IC" => 𝓘(ℂ, E)
local notation "IE" => 𝓘(ℝ, E)

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem contMDiffAt_chart_of_holomorphic (ha : K.AtlasCompatible n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {p : X} (hp : p ∈ c.source) : ContMDiffAt IR IE ∞ c p := by
  apply contMDiffAt_pi_space.mpr
  intro i
  let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact (K.smooth_and_linear_on ha c.open_source
    (L.differentiable.mdifferentiable.comp_mdifferentiableOn hc)).1.contMDiffAt
      (c.open_source.mem_nhds hp)

/-- Full real rank of the coordinate change between the two structures. -/
theorem real_chart_transition (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {p : X} (hp : p ∈ c.source) :
    let d := chartAt V p
    let F := d.symm.trans c
    ContDiffAt ℝ ∞ F (d p) ∧ Function.Bijective (fderiv ℝ F (d p)) := by
  intro d F
  have hdp : p ∈ d.source := mem_chart_source _ _
  have hd : ContMDiffAt IR IR ∞ d.symm (d p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (d.map_source hdp)
  have hpc : d.symm (d p) ∈ c.source := by rwa [d.left_inv hdp]
  have hF : ContDiffAt ℝ ∞ F (d p) :=
    ((K.contMDiffAt_chart_of_holomorphic ha c hc hpc).comp _ hd).contDiffAt
  obtain ⟨R,M,hR,hM,hdec⟩ := inverse_decay K ha hdim c hc hp
  change ∀ k : ℕ, ∀ z ∈ closedBall (c p) (R*(1/4096)^k),
    ‖d (c.symm z) - d p‖ ≤ M*(1/128)^k at hdec
  have hinj : Function.Injective (fderiv ℝ F (d p)) := by
    apply injective_of_decay hF hR hM
    filter_upwards [d.open_target.mem_nhds (d.map_source hdp),
      hd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hpc)] with x hx hx'
    intro k hk
    change ‖c (d.symm x) - c (d.symm (d p))‖ ≤ _ at hk
    rw [d.left_inv hdp] at hk
    have h := hdec k (c (d.symm x)) (by rwa [mem_closedBall,dist_eq_norm])
    rwa [c.left_inv hx',d.right_inv hx] at h
  have hfin : Module.finrank ℝ V = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,hdim,mul_comm]
  exact ⟨hF,hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Any holomorphic local homeomorphism to the coordinate space has
a real-smooth inverse at every target point. -/
theorem contMDiffAt_chart_symm (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {z : E} (hz : z ∈ c.target) : ContMDiffAt IE IR ∞ c.symm z := by
  let p := c.symm z
  let d := chartAt V p
  let F := d.symm.trans c
  have hp : p ∈ c.source := c.map_target hz
  have hF : z ∈ F.target := ⟨hz,mem_chart_source _ _⟩
  obtain ⟨hs,hb⟩ := K.real_chart_transition ha hdim c hc hp
  let L := (LinearEquiv.ofBijective (fderiv ℝ F (d p)).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt F (L : V →L[ℝ] E) (F.symm z) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hi := F.contDiffAt_symm (f₀':=L) hF hd hs
  exact contMDiffAt_iff_target.mpr ⟨c.continuousAt_symm hz,hi.contMDiffAt⟩

/-- Full rank of the forward real manifold differential. -/
theorem bijective_chart_mvfderiv (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (c : OpenPartialHomeomorph X E) (hc : MDifferentiableOn IC IC c c.source)
    {p : X} (hp : p ∈ c.source) : Function.Bijective (mvfderiv IR c p) := by
  have hD : c.MDifferentiable IR IE := by
    constructor
    · exact fun _ hx => ((K.contMDiffAt_chart_of_holomorphic ha c hc hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · exact fun _ hz => ((K.contMDiffAt_chart_symm ha hdim c hc hz).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  exact ⟨hD.mfderiv_injective hp,hD.mfderiv_surjective hp⟩

/-- Smoothness holds on the whole target of each preferred chart. -/
theorem contMDiffOn_chartAt_symm (ha : K.AtlasCompatible n) (hdim : m = 2*n) (p : X) :
    ContMDiffOn IE IR ∞ (chartAt E p).symm (chartAt E p).target :=
  fun _ hz => (K.contMDiffAt_chart_symm ha hdim (chartAt E p)
    (mdifferentiable_chart (I:=IC) p).1 hz).contMDiffWithinAt

/-- The coordinate differential of a preferred chart is an isomorphism
throughout its source, including at the center. -/
theorem bijective_chartAt_mvfderiv (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (p : X) {x : X} (hx : x ∈ (chartAt E p).source) :
    Function.Bijective (mvfderiv IR (chartAt E p) x) :=
  K.bijective_chart_mvfderiv ha hdim _ (mdifferentiable_chart (I:=IC) p).1 hx

section Metric

variable {Y : Type*} [MetricSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {g' : RiemannianMetric m Y} {D' : LeviCivitaData g'}
  (K' : ParallelComplexStructure D')
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]

/-- The inverse-chart hypothesis used by holomorphic flow arguments
is automatic for every compatible Kähler atlas in matching dimensions. -/
theorem realInverseCharts (ha : K'.AtlasCompatible n) (hdim : m = 2*n) :
    ParallelTranslation.RealInverseCharts m n Y := by
  intro p c
  have hc : MDifferentiableOn IC IC c c.source :=
    (mdifferentiable_chart (I:=IC) p).1
  exact (K'.contMDiffAt_chart_symm ha hdim c hc
    (c.map_source (mem_chart_source _ _))).mdifferentiableAt (by simp)

end Metric

end KahlerRigidity.Liu.ParallelComplexStructure
