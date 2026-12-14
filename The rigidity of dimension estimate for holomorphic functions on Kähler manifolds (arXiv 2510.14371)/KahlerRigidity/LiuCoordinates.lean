import KahlerRigidity.LiuAnalytic
import KahlerRigidity.LiuLocalMetric
import KahlerRigidity.Taylor
import KahlerRigidity.Manifold
import PoincareLib.Geometry.Riemannian.Distance.CompleteBalls

/-! # Intrinsic metric and holomorphic jets -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g}

/-- Completeness supplies properness for the metric used by the growth spaces. -/
theorem proper_of_complete (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) : ProperSpace X := by
  constructor
  intro p r
  rcases le_or_gt 0 r with hr|hr
  · have he : Metric.closedBall p r = {y | g.edist p y ≤ ENNReal.ofReal r} := by
      ext y
      rw [Metric.mem_closedBall, dist_comm, hd, Set.mem_ofPred_eq,
        ← ENNReal.ofReal_le_ofReal_iff hr, ENNReal.ofReal_toReal (g.edist_ne_top p y)]
    rw [he]
    exact g.isCompact_closedBall_of_metricComplete hc p r
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty

variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

omit [ConnectedSpace X] in
/-- Center the preferred chart and construct the input for the actual
Taylor coefficient maps of the rigidity project. -/
def ParallelComplexStructure.coordinates (K : ParallelComplexStructure D)
    (ha : K.AtlasCompatible d) (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    AnalyticCoordinates (Fin d) (holomorphicAlgebra d) p := by
  let c := chartAt (Fin d → ℂ) p
  have hp : p ∈ c.source := mem_chart_source _ _
  refine ⟨fun z => c.symm (c p + z), by simp [c.left_inv hp], fun y => c y - c p, ?_, ?_, ?_⟩
  · filter_upwards [c.open_source.mem_nhds hp] with y hy
    rw [add_sub_cancel, c.left_inv hy]
  · simpa only [c, dist_eq_norm] using smooth_control hd p (ha p).1
  · intro f
    have h : AnalyticAt ℂ (fun z => c p + z) 0 := analyticAt_const.add analyticAt_id
    have hf : AnalyticAt ℂ (f.val ∘ c.symm) (c p + 0) := by
      rw [add_zero]
      exact analytic_chart p f.property
    exact hf.comp h

end KahlerRigidity.Liu
