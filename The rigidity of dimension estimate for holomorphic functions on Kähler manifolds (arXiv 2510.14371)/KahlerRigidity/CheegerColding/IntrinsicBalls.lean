import KahlerRigidity.CheegerColding.Segment
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Branch.Complete
import PoincareLib.Geometry.Riemannian.Heat.Energy.VolumeSupport

/-!
# Intrinsic balls and volume on a complete manifold

The distance used for blow-downs agrees with the retained Riemannian
distance. We transport minimizing segments and compactness to this metric
and use the intrinsic Hausdorff volume with its Borel measurable structure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT MeasureTheory Metric
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- The balls agree for every real radius, including the empty balls. -/
theorem metric_ball_eq_intrinsic (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (r : ℝ) : ball p r = g.ball p r := by
  ext y
  change dist y p < r ↔ g.edist p y < ENNReal.ofReal r
  rw [dist_comm, hd, ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top p y)]

/-- Complete Riemannian manifolds admit the metric segments used in
the iteration of line splittings. -/
theorem hasSegments_of_complete (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) : HasSegments X := by
  intro p q
  obtain ⟨_, _, γ, _, h₀, h₁, hγ⟩ := g.exists_minimizing_geodesic_of_metricComplete hc p q
  refine ⟨γ, h₀, h₁, fun s hs t ht => ?_⟩
  rw [hd, hγ s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    Real.dist_eq, hd]

variable [MeasurableSpace X] [BorelSpace X]

/-- Compact closure from metric completeness gives finite ball volume. -/
theorem volume_ball_ne_top (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) (r : ℝ) (_hr : 0 < r) :
    g.volumeMeasure (ball p r) ≠ ⊤ := by
  rw [metric_ball_eq_intrinsic hd]
  exact ((measure_mono subset_closure).trans_lt
    (g.volumeMeasure_lt_top_of_isCompact (g.isCompact_closure_ball_of_metricComplete hc p r))).ne

omit [PreconnectedSpace X] in
/-- Full support of the Riemannian volume gives positive mass on metric balls. -/
theorem volume_ball_pos (p : X) (r : ℝ) (hr : 0 < r) :
    0 < g.volumeMeasure (ball p r) :=
  measure_ball_pos g.volumeMeasure p hr

end KahlerRigidity.CheegerColding

