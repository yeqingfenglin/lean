import KahlerRigidity.Euclidean
import KahlerRigidity.CheegerColding.Volume
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sharpness of the N₃ bound

The compact factor in Section 1.2 is invisible to holomorphic functions.
Its finite volume bounds the volume ratio in Remark 1.10 by a constant
times the inverse square radius, uniformly in the center.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set MeasureTheory Filter Metric
open scoped Manifold Topology ENNReal ContDiff

namespace KahlerRigidity

section CompactObstruction

variable {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℂ, K) 1 Y]
    [CompactSpace Y] [PreconnectedSpace Y] [Nontrivial Y]

/-- A compact connected complex submanifold with at least two points
prevents even a holomorphic injection into a complex normed space. -/
theorem compact_fiber_no_embedding {V F X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace V X]
    {i : Y → X} (hi : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, V) i)
    (hinj : Function.Injective i)
    {f : X → F} (hf : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, F) f) :
    ¬ Function.Injective f := by
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  exact fun h => hyz (hinj (h ((hf.comp hi).apply_eq_of_compactSpace y z)))

theorem not_biholomorphic_of_compact_fiber {n : ℕ} {X : Type*}
    [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    {i : Y → X} (hi : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, Fin n → ℂ) i)
    (hinj : Function.Injective i) : ¬ BiholomorphicToSpace n X := by
  rintro ⟨e, he, _⟩
  exact compact_fiber_no_embedding hi hinj he e.injective

/-- In the product atlas the obstruction is the vertical slice over
any point of the first factor. -/
theorem compact_factor_no_embedding {H X F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace H X] (x : X)
    {f : X × Y → F} (hf : MDifferentiable (𝓘(ℂ, H).prod 𝓘(ℂ, K)) 𝓘(ℂ, F) f) :
    ¬ Function.Injective f := by
  have h : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, F) (fun y => f (x, y)) :=
    hf.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  exact fun hinj => hyz (congrArg Prod.snd (hinj (h.apply_eq_of_compactSpace y z)))

end CompactObstruction

namespace CompactFactor

/-- The distance of a Riemannian product, with the usual product
topology and uniformity on the original Cartesian product type. -/
abbrev productMetric (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricSpace (X × Y) where
  toPseudoMetricSpace := WithLp.pseudoMetricSpaceToProd 2 X Y
  eq_of_dist_eq_zero h := WithLp.toLp_injective 2 (eq_of_dist_eq_zero h)

section RiemannianProduct

-- The product distance used below is the Euclidean sum of squares.
attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

section ProductMetric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem productMetric_dist (x y : X × Y) :
    letI := productMetric X Y
    dist x y = Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) := by
  change dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = _
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  rw [show ENNReal.toReal 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

theorem dist_fst_le (x y : X × Y) :
    letI := productMetric X Y
    dist x.1 y.1 ≤ dist x y :=
  WithLp.dist_fst_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem dist_fixed_snd (x y : X) (q : Y) :
    letI := productMetric X Y
    dist (x, q) (y, q) = dist x y := by
  rw [productMetric_dist]
  simp [Real.sqrt_sq dist_nonneg]

end ProductMetric

/-- Restriction to a horizontal slice and pullback along the projection
preserve the growth space for the Riemannian product distance. -/
def productEquiv {H K X Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    [MetricSpace X] [MetricSpace Y] [ChartedSpace H X] [ChartedSpace K Y]
    [CompactSpace Y] [PreconnectedSpace Y] [IsManifold 𝓘(ℂ, K) 1 Y]
    (p : X) (q : Y) (d : ℕ) :
    letI := productMetric X Y
    growthSpace (holAlgebra 𝓘(ℂ, H) X) p d ≃ₗ[ℂ]
      growthSpace (holAlgebra (𝓘(ℂ, H).prod 𝓘(ℂ, K)) (X × Y)) (p, q) d := by
  letI := productMetric X Y
  let A := holAlgebra 𝓘(ℂ, H) X
  let B := holAlgebra (𝓘(ℂ, H).prod 𝓘(ℂ, K)) (X × Y)
  have hπ (z : X × Y) : dist p z.1 ≤ dist (p, q) z := dist_fst_le (p,q) z
  have hh (f : X → ℂ) (hf : f ∈ A) : f ∘ Prod.fst ∈ B :=
    MDifferentiable.comp (show MDifferentiable 𝓘(ℂ, H) 𝓘(ℂ, ℂ) f from hf)
      mdifferentiable_fst
  apply LinearEquiv.ofBijective (pullbackMap A B Prod.fst p (p,q) d rfl hπ hh)
  refine ⟨pullback_injective A B Prod.fst p (p,q) d rfl hπ hh (fun x => ⟨(x,q), rfl⟩), ?_⟩
  intro f
  have hf : MDifferentiable (𝓘(ℂ, H).prod 𝓘(ℂ, K)) 𝓘(ℂ, ℂ) f.val := f.property.1
  have hr : (fun x => f.val (x,q)) ∈ A :=
    hf.comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hg : HasGrowth p d (fun x => f.val (x,q)) :=
    ((mem_growthSpace.mp f.property).2).pullback (π := fun x => (x,q)) rfl
      (fun x => (dist_fixed_snd p x q).le)
  refine ⟨⟨_, mem_growthSpace.mpr ⟨hr, hg⟩⟩, ?_⟩
  apply Subtype.ext
  funext z
  have hv : MDifferentiable 𝓘(ℂ, K) 𝓘(ℂ, ℂ) (fun y => f.val (z.1,y)) :=
    hf.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  exact hv.apply_eq_of_compactSpace q z.2

/-- The first factor has complex dimension m. -/
abbrev Base (m : ℕ) := EuclideanSpace ℂ (Fin m)

theorem product_dimension {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [MetricSpace Y] [ChartedSpace K Y] [CompactSpace Y] [PreconnectedSpace Y]
    [IsManifold 𝓘(ℂ, K) 1 Y] (m d : ℕ) (q : Y) :
    letI := productMetric (Base m) Y
    Module.finrank ℂ (growthSpace
      (holAlgebra (𝓘(ℂ, Base m).prod 𝓘(ℂ, K)) (Base m × Y)) (0,q) d) =
      N₃ (m+1) d := by
  exact (productEquiv (0 : Base m) q d).finrank_eq.symm.trans (euclidean_dimension m d)

section Volume

open CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] (m : ℕ) (ν : Measure Y)
    [IsFiniteMeasure ν]

/-- A ball in the product lies in the full cylinder over its projection. -/
theorem volume_ratio_bound (p : Base m × Y) {r : ℝ} (hr : 0 < r) :
    letI := productMetric (Base m) Y
    volumeRatio ((volume : Measure (Base m)).prod ν) (m+1) p r ≤
       (volume (ball (0 : Base m) 1)).toReal * (ν univ).toReal / r^2 := by
  let _ := productMetric (Base m) Y
  have hdim : Module.finrank ℝ (Base m) = 2*m := by
    rw [← Module.finrank_mul_finrank ℝ ℂ]
    simp [Base, Complex.finrank_real_complex]
  have he : ball p r ⊆ (ball p.1 r) ×ˢ (univ : Set Y) := fun x hx =>
    ⟨mem_ball.mpr ((dist_fst_le x p).trans_lt (mem_ball.mp hx)), mem_univ _⟩
  have hlt : ((volume : Measure (Base m)).prod ν) ((ball p.1 r) ×ˢ (univ : Set Y)) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
  have hm := ENNReal.toReal_mono hlt (measure_mono he)
  rw [Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hr, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hm
  unfold volumeRatio
  refine (div_le_div_of_nonneg_right hm (pow_nonneg hr.le _)).trans_eq ?_
  rw [show 2 * (m+1) = 2*m+2 by omega, pow_add]
  field_simp

/-- Collapse holds even when the center moves arbitrarily with the radius. -/
theorem volume_ratio_tendsto_zero (p : ℝ → Base m × Y) :
    letI := productMetric (Base m) Y
    Tendsto (fun r => volumeRatio ((volume : Measure (Base m)).prod ν) (m+1) (p r) r)
      atTop (𝓝 0) := by
  let _ := productMetric (Base m) Y
  let c := (volume (ball (0 : Base m) 1)).toReal * (ν univ).toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun r => c/r^2) tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n:=2) (by norm_num))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact volumeRatio_nonneg _ _ _ hr
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact volume_ratio_bound m ν _ hr

theorem not_maximal_volume_growth :
    letI := productMetric (Base m) Y
    ¬ MaximalVolumeGrowth ((volume : Measure (Base m)).prod ν) (m+1) := by
  let _ := productMetric (Base m) Y
  rintro ⟨p, c, hc, h⟩
  obtain ⟨r, hlt, hr⟩ := (((volume_ratio_tendsto_zero m ν (fun _ => p)).eventually
    (gt_mem_nhds hc)).and (eventually_gt_atTop 0)).exists
  exact hlt.not_ge ((le_div_iff₀ (pow_pos hr _)).mpr (h r hr))

end Volume

end RiemannianProduct

end CompactFactor

end KahlerRigidity
