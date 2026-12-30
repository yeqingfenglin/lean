import KahlerRigidity.CoverMetric
import KahlerRigidity.CheegerColding.IntrinsicBalls
import KahlerRigidity.CheegerColding.MovingCenter
import Mathlib.Geometry.Manifold.Complex
import KahlerRigidity.LiuRicci
import KahlerRigidity.LiuRatios
import KahlerRigidity.LiuThreeCircle
import PoincareLib.Topology.Covering.Universal.Covering
import PoincareLib.Geometry.Manifold.Covering.LocalDiffeomorph
import PoincareLib.Geometry.Riemannian.Covering.Completeness
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric
import PoincareLib.Geometry.Riemannian.Connection.Construction
import PoincareLib.Geometry.Riemannian.Connection.Pullback
import PoincareLib.Geometry.Riemannian.Curvature.LocalIsometry

/-!
# The universal covering in the first rigidity argument

The complex and real atlases are lifted by the same projection. The
distance on the covering space is the intrinsic distance of the pullback
metric. Short comparison paths lift inside a single inverse branch.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Set Filter PoincareMT
open scoped Manifold Topology ContDiff Bundle ENNReal

namespace KahlerRigidity

variable {m n d : ℕ}

/-- The closed interval convention also gives the extension to the real
line used in the proof of distance lifting. -/
theorem HasSegments.of_unitInterval {X : Type*} [MetricSpace X]
    (h : CheegerColding.HasSegments X) : HasSegments X := by
  intro x y
  obtain ⟨γ,h₀,h₁,hγ⟩ := h x y
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let f : ℝ → X := fun t => γ (p t)
  have hle (s t : ℝ) : dist (f s) (f t) ≤ dist x y * dist s t := by
    change dist (γ (p s)) (γ (p t)) ≤ _
    rw [hγ _ (p s).property _ (p t).property,mul_comm]
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    simpa only [NNReal.coe_one,one_mul] using! (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 from zero_le_one)).dist_le_mul s t
  have hcont : LipschitzWith ⟨dist x y,dist_nonneg⟩ f :=
    LipschitzWith.of_dist_le_mul hle
  refine ⟨⟨f,hcont.continuous⟩,?_,?_,fun s t => (hle s t).trans_eq (by rw [Real.dist_eq])⟩
  · change γ (p 0) = _
    simpa [p,projIcc] using h₀
  · change γ (p 1) = _
    simpa [p,projIcc] using h₁

theorem HasSegments.of_metricComplete {X : Type*} [MetricSpace X] [PreconnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    {g : RiemannianMetric m X} (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) : HasSegments X :=
  .of_unitInterval (CheegerColding.hasSegments_of_complete hc hd)

/-- For the lifted complex atlas the local inverses are holomorphic. -/
theorem sheets_of_localDiffeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
    {p : X → Y}
    (h : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 p) :
    HasHolomorphicSheets n p :=
  fun x => ⟨(h x).localInverse,(h x).localInverse_mdifferentiableAt one_ne_zero,
    (h x).localInverse_eventuallyEq_left⟩

section Distance

variable {U X : Type*} [MetricSpace U] [MetricSpace X]
  [PreconnectedSpace U] [PreconnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {p : U → X}

omit [PreconnectedSpace U] [PreconnectedSpace X] [IsManifold (𝓡 m) ∞ U]
    [IsManifold (𝓡 m) ∞ X] in
/-- A continuous lift of a smooth curve is smooth. -/
theorem contMDiff_lift {γ : ℝ → X} {η : ℝ → U}
    (hp : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ p)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 m) 1 γ) (hη : Continuous η)
    (he : p ∘ η = γ) : ContMDiff 𝓘(ℝ,ℝ) (𝓡 m) 1 η := by
  intro t
  have hi := hp (η t)
  have hi' : ContMDiffAt (𝓡 m) (𝓡 m) 1 hi.localInverse (γ t) := by
    rw [← congrFun he t]
    exact hi.localInverse_contMDiffAt.of_le (by simp)
  apply (hi'.comp t (hγ t)).congr_of_eventuallyEq
  rw [← he]
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto (hη.tendsto t)).symm

omit [PreconnectedSpace X] in
/-- Local equality of intrinsic distances under the differential pullback.
If a shorter comparison path existed downstairs, its lift would be short
enough to end on the original sheet and contradict the upstairs distance. -/
theorem locallyPreservesDistances_of_pullback
    (g : RiemannianMetric m X) (hp : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ p)
    (hcov : IsCoveringMap p)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hu : ∀ x y, dist x y = ((g.pullbackOfLocalDiffeomorph p hp).edist x y).toReal) :
    LocallyPreservesDistances p := by
  let G := g.pullbackOfLocalDiffeomorph p hp
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : U → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x
  obtain ⟨e,hx,he⟩ := hp.isLocalHomeomorph x
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hx)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [hd,hu]
  apply congrArg ENNReal.toReal
  apply le_antisymm (G.edist_map_le_of_metric_pullback g hp.contMDiff (fun _ _ _ => rfl) x y)
  change G.edist x y ≤ g.edist (p x) (p y)
  by_contra! h
  obtain ⟨γ,h₀,h₁,hγ,hL,_⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  let c : C(ℝ,X) := ⟨γ,hγ.continuous⟩
  obtain ⟨η,⟨hη₀,heq⟩,_⟩ := hcov.existsUnique_continuousMap_lifts c 0 x h₀.symm
  have heq' : p ∘ η = γ := heq
  have hη := contMDiff_lift hp hγ η.continuous heq'
  have hshort : G.edist x (η 1) < G.edist x y := by
    have hlen : G.edist x (η 1) ≤ G.pathELength η 0 1 :=
      Manifold.riemannianEDist_le_pathELength hη.contMDiffOn hη₀ rfl zero_le_one
    rw [G.pathELength_map_of_metric_pullback g hp.contMDiff (fun _ _ _ => rfl)
      η hη,heq'] at hlen
    exact hlen.trans_lt hL
  have hnear : η 1 ∈ e.source := by
    apply hb
    rw [Metric.mem_ball,dist_comm,hu]
    apply (ENNReal.toReal_mono (G.edist_ne_top x y) hshort.le).trans_lt
    simpa only [Metric.mem_ball,dist_comm y x, hu x y] using! hy
  have hpy : p (η 1) = p y := (congrFun heq' 1).trans h₁
  rw [he] at hpy
  exact hshort.ne (congrArg (G.edist x) (e.injOn hnear (hb hy) hpy))

end Distance

namespace Liu.ParallelComplexStructure

open VectorField

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : U → X}
  (hp : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ p)

local notation "I₀" => 𝓡 m

include hp

omit [IsManifold I₀ ∞ U] [IsManifold I₀ ∞ X] in
private theorem derivative_invertible (x : U) :
    (mfderiv I₀ I₀ p x).IsInvertible :=
  ⟨hp.mfderivToContinuousLinearEquiv (by simp) x,rfl⟩

/-- Every smooth germ upstairs is the pullback of a smooth germ on the
base. Use the inverse branch through the given point. -/
private theorem local_field {V : (z : U) → TangentSpace I₀ z} {x : U}
    (hv : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) x) :
    ∃ W : (z : X) → TangentSpace I₀ z,
      ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% W) (p x) ∧
      ∀ᶠ y in 𝓝 x, V y = mpullback I₀ I₀ p W y := by
  let e := (hp x).localInverse
  let W := mpullback I₀ I₀ e V
  have h₀ := (hp x).localInverse_mem_target
  have hV : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) (e (p x)) := by
    rw [show e (p x) = x from (hp x).localInverse_left_inv h₀]
    exact hv
  have he : (mfderiv I₀ I₀ e (p x)).IsInvertible :=
    ⟨(hp x).localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp),rfl⟩
  refine ⟨W,hV.mpullback_vectorField_preimage (hp x).localInverse_contMDiffAt he
    (by simp),?_⟩
  filter_upwards [e.open_target.mem_nhds h₀] with y hy
  have hpy : p y ∈ e.source := by
    rw [show p y = e.symm y from (hp x).choose_spec.2 hy]
    exact e.symm.map_source hy
  have he' := e.isLocalDiffeomorphAt I₀ I₀ ∞ hpy
  have hi : (mfderiv I₀ I₀ e (p y)).IsInvertible :=
    ⟨he'.mfderivToContinuousLinearEquiv (by simp),rfl⟩
  have hh : e ∘ p =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy) (hp x).localInverse_eqOn_left
  have hcomp := hh.mfderiv_eq (I := I₀) (I' := I₀)
  rw [mfderiv_comp y (he'.mdifferentiableAt (by simp)) (hp.mdifferentiable (by simp) y),
    mfderiv_id] at hcomp
  apply (derivative_invertible hp y).injective
  rw [mpullback_apply,(derivative_invertible hp y).self_apply_inverse]
  apply hi.injective
  rw [show W (p y) = _ from mpullback_apply,hi.self_apply_inverse]
  have hval := congrArg (fun L => L (V y)) hcomp
  exact hval.trans (congrArg (fun z => (show EuclideanSpace ℝ (Fin m) from V z))
    hh.eq_of_nhds.symm)

/-- Pull the complex structure back by the pointwise inverse
differential. -/
def liftedJ (p : U → X) (x : U) : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x :=
  (mfderiv I₀ I₀ p x).inverse.comp ((K.J (p x)).comp (mfderiv I₀ I₀ p x))

omit [IsManifold I₀ ∞ U] in
theorem liftedJ_intertwines (x : U) (w : TangentSpace I₀ x) :
    mfderiv I₀ I₀ p x (K.liftedJ p x w) = K.J (p x) (mfderiv I₀ I₀ p x w) :=
  (derivative_invertible hp x).self_apply_inverse _

omit [IsManifold I₀ ∞ U] in
private theorem liftedJ_on_pullback (W : (z : X) → TangentSpace I₀ z) (x : U) :
    K.liftedJ p x (mpullback I₀ I₀ p W x) =
      mpullback I₀ I₀ p (fun z => K.J z (W z)) x := by
  unfold liftedJ
  simp only [ContinuousLinearMap.comp_apply,mpullback_apply,
    (derivative_invertible hp x).self_apply_inverse]

theorem liftedJ_smooth (V : (z : U) → TangentSpace I₀ z) (x : U)
    (hv : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) x) :
    ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% (fun y => K.liftedJ p y (V y))) x := by
  obtain ⟨W,hw,he⟩ := local_field hp hv
  apply ((K.smooth W _ hw).mpullback_vectorField_preimage (hp.contMDiff x)
    (derivative_invertible hp x) (by simp)).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  simp only [hy,K.liftedJ_on_pullback hp]

variable (D' : LeviCivitaData (g.pullbackOfLocalDiffeomorph p hp))

theorem liftedJ_parallel (V : (z : U) → TangentSpace I₀ z) (x : U)
    (hv : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% V) x) (w : TangentSpace I₀ x) :
    D'.connection (fun y => K.liftedJ p y (V y)) x w =
      K.liftedJ p x (D'.connection V x w) := by
  obtain ⟨W,hw,he⟩ := local_field hp hv
  have htransport (Y : (z : U) → TangentSpace I₀ z) (Z : (z : X) → TangentSpace I₀ z)
      (hY : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% Y) x)
      (hZ : ContMDiffAt I₀ ((I₀).prod I₀) ∞ (T% Z) (p x))
      (h : ∀ᶠ y in 𝓝 x, Y y = mpullback I₀ I₀ p Z y) :
      D'.connection Y x w = (mfderiv I₀ I₀ p x).inverse
        (D.connection Z (p x) (mfderiv I₀ I₀ p x w)) := by
    have hz := hZ.mpullback_vectorField_preimage (hp.contMDiff x)
      (derivative_invertible hp x) (by simp)
    rw [D'.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hY.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp)) (by simp) h]
    exact D'.connection_mpullback_of_metric_pullback D (hp.contMDiff x)
      (Eventually.of_forall (derivative_invertible hp))
      (Eventually.of_forall fun _ _ _ => rfl) (hZ.mdifferentiableAt (by simp)) w
  rw [htransport _ _ (K.liftedJ_smooth hp V x hv) (K.smooth W _ hw) (by
    filter_upwards [he] with y hy
    rw [hy,K.liftedJ_on_pullback hp]),htransport V W hv hw he,K.parallel W _ hw]
  simp only [liftedJ,ContinuousLinearMap.comp_apply,
    (derivative_invertible hp x).self_apply_inverse]

/-- The pullback Levi-Civita connection is compatible with the lifted
complex structure. -/
def pullback : ParallelComplexStructure D' where
  J := K.liftedJ p
  sq x u := by
    apply (derivative_invertible hp x).injective
    rw [K.liftedJ_intertwines hp,K.liftedJ_intertwines hp,K.sq,map_neg]
  isometry x u v := by
    rw [RiemannianMetric.pullbackOfLocalDiffeomorph_inner,K.liftedJ_intertwines hp,
      K.liftedJ_intertwines hp,K.isometry]
    rfl
  smooth := K.liftedJ_smooth hp
  parallel := K.liftedJ_parallel hp D'

theorem pullback_nonnegative (hb : K.NonnegativeBisectional) :
    (K.pullback hp D').NonnegativeBisectional := by
  intro x u v
  change 0 ≤ D'.curvatureTensor x u (K.liftedJ p x u) v (K.liftedJ p x v)
  rw [D'.curvatureTensor_eq_of_local_isometry D isOpen_univ hp.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x),K.liftedJ_intertwines hp,K.liftedJ_intertwines hp]
  exact hb _ _ _

/-- The lifted complex charts are the original coordinates composed
with the covering projection, hence satisfy the same real smoothness
and intertwining equations. -/
theorem pullback_atlas [ChartedSpace (Fin n → ℂ) X]
    (ha : K.AtlasCompatible n) (hf : IsLocalHomeomorph p) :
    letI := Poincare.Manifold.LocalHomeomorphLift.chartedSpace (H := Fin n → ℂ) hf
    (K.pullback hp D').AtlasCompatible n := by
  let := Poincare.Manifold.LocalHomeomorphLift.chartedSpace (H := Fin n → ℂ) hf
  intro x
  have hchart : ⇑(chartAt (Fin n → ℂ) x) = (chartAt (Fin n → ℂ) (p x)) ∘ p :=
    funext (Poincare.Manifold.LocalHomeomorphLift.localChart_apply hf x)
  have hx := (ha (p x)).1
  constructor
  · rw [hchart]
    exact hx.comp x (hp.contMDiff x)
  intro w
  rw [hchart]
  unfold mvfderiv
  rw [mfderiv_comp x (hx.mdifferentiableAt (by simp)) (hp.mdifferentiable (by simp) x)]
  change mvfderiv I₀ (chartAt (Fin n → ℂ) (p x)) (p x)
      (mfderiv I₀ I₀ p x (K.liftedJ p x w)) =
    Complex.I • mvfderiv I₀ (chartAt (Fin n → ℂ) (p x)) (p x) (mfderiv I₀ I₀ p x w)
  rw [K.liftedJ_intertwines hp]
  exact (ha (p x)).2 _

end Liu.ParallelComplexStructure

namespace CoverLift

open Poincare.Topology

/-- Balls in the chart image give simply connected neighbourhoods. -/
theorem semilocallySimplyConnected (m : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] : SemilocallySimplyConnectedSpace X := by
  apply SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
  intro x
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hx : x ∈ c.source := mem_chart_source _ _
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  let B := Metric.ball (c x) ε
  let A := c.symm '' B
  have ho : IsOpen A := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hε'
  have hA : x ∈ A := ⟨c x,Metric.mem_ball_self hε,c.left_inv hx⟩
  let e : B ≃ₜ A := c.symm.homeomorphOfImageSubsetSource hε' rfl
  let : ContractibleSpace B :=
    (convex_ball (c x) ε).contractibleSpace ⟨c x,Metric.mem_ball_self hε⟩
  let : ContractibleSpace A := e.contractibleSpace_iff.mp inferInstance
  exact ⟨A,ho.mem_nhds hA,show SimplyConnectedSpace A from inferInstance⟩

private theorem hausdorff {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
    [T2Space X] {p : U → X} (h : IsCoveringMap p) : T2Space U := by
  constructor
  intro u v hne
  by_cases e : p u = p v
  · exact h.isSeparatedMap u v e hne
  obtain ⟨A,B,ha,hb,hu,hv,hd⟩ := t2_separation e
  exact ⟨p ⁻¹' A,p ⁻¹' B,ha.preimage h.continuous,hb.preimage h.continuous,
    hu,hv,hd.preimage p⟩

end CoverLift

open Liu
universe u

/-- The geometric data on a simply connected cover, with intrinsic
distance, the two lifted atlases, and the comparison to the source.
Existence is proved below for every connected complete source. -/
structure KahlerLift {X : Type u} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g}
    (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (K : ParallelComplexStructure D) where
  V : Type u
  [metric : MetricSpace V]
  [simplyConnected : SimplyConnectedSpace V]
  [realCharts : ChartedSpace (EuclideanSpace ℝ (Fin m)) V]
  [smooth : IsManifold (𝓡 m) ∞ V]
  [complexCharts : ChartedSpace (Fin n → ℂ) V]
  [complexManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) 1 V]
  G : RiemannianMetric m V
  connection : LeviCivitaData G
  structureJ : ParallelComplexStructure connection
  proj : V → X
  cover : IsCoveringMap proj
  onto : Function.Surjective proj
  real : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ proj
  complex : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 proj
  complete : MetricComplete G
  intrinsic : ∀ x y, dist x y = (G.edist x y).toReal
  compatible : structureJ.AtlasCompatible n
  inner : ∀ x a b, G.inner x a b = g.inner (proj x)
    (mfderiv (𝓡 m) (𝓡 m) proj x a) (mfderiv (𝓡 m) (𝓡 m) proj x b)
  intertwines : ∀ x a, mfderiv (𝓡 m) (𝓡 m) proj x (structureJ.J x a) =
    K.J (proj x) (mfderiv (𝓡 m) (𝓡 m) proj x a)
  distances : LocallyPreservesDistances proj

attribute [instance] KahlerLift.metric KahlerLift.simplyConnected KahlerLift.realCharts
  KahlerLift.smooth KahlerLift.complexCharts KahlerLift.complexManifold

section Universal

open Poincare.Topology Poincare.Manifold.LocalHomeomorphLift

variable {X : Type u} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

/-- The universal covering endowed with the complete pullback metric
and the lifted parallel complex structure. The only geometric inputs
here are completeness, the distance identification and compatibility
of the real and complex atlases. -/
theorem Liu.ParallelComplexStructure.exists_universal_cover
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) :
    Nonempty (KahlerLift n K) := by
  let : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : SemilocallySimplyConnectedSpace X := CoverLift.semilocallySimplyConnected m X
  obtain ⟨U,tU,hU,_,p,hcov,hs⟩ := Poincare.Topology.exists_simplyConnected_cover X
  let : TopologicalSpace U := tU
  let : SimplyConnectedSpace U := hU
  have hp := hcov.isLocalHomeomorph
  let := chartedSpace (H := EuclideanSpace ℝ (Fin m)) hp
  let := isManifold hp (𝓡 m) ∞
  let := chartedSpace (H := Fin n → ℂ) hp
  let := isManifold hp 𝓘(ℂ, Fin n → ℂ) 1
  let : T2Space U := CoverLift.hausdorff hcov
  let : LocallyCompactSpace U :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) U
  have hr := isLocalDiffeomorph hp (𝓡 m) ∞
  have hz := isLocalDiffeomorph hp 𝓘(ℂ, Fin n → ℂ) 1
  let G := g.pullbackOfLocalDiffeomorph p hr
  have hG : MetricComplete G := g.metricComplete_pullbackOfLocalDiffeomorph p hr hcov hc
  let D' := G.leviCivitaData
  let K' := K.pullback hr D'
  let : MetricSpace U := G.toMetricSpace
  exact ⟨{
    V := U
    G := G
    connection := D'
    structureJ := K'
    proj := p
    cover := hcov
    onto := hs
    real := hr
    complex := hz
    complete := hG
    intrinsic := G.toMetricSpace_dist
    compatible := K.pullback_atlas hr D' ha hp
    inner := fun _ _ _ => rfl
    intertwines := K.liftedJ_intertwines hr
    distances := locallyPreservesDistances_of_pullback g hr hcov hd G.toMetricSpace_dist }⟩

end Universal

namespace KahlerLift

variable {X : Type u} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  {K : ParallelComplexStructure D} (L : KahlerLift n K)

/-- The bisectional curvature of the lifted metric is evaluated on
the projected vectors, without a normalization factor. -/
theorem bisectional (x : L.V) (v w : TangentSpace (𝓡 m) x) :
    L.connection.curvatureTensor x v (L.structureJ.J x v) w (L.structureJ.J x w) =
      D.curvatureTensor (L.proj x)
        (mfderiv (𝓡 m) (𝓡 m) L.proj x v)
        (K.J (L.proj x) (mfderiv (𝓡 m) (𝓡 m) L.proj x v))
        (mfderiv (𝓡 m) (𝓡 m) L.proj x w)
        (K.J (L.proj x) (mfderiv (𝓡 m) (𝓡 m) L.proj x w)) := by
  rw [L.connection.curvatureTensor_eq_of_local_isometry D isOpen_univ
    L.real.contMDiff.contMDiffOn (fun y _ => L.inner y) (mem_univ x),
    L.intertwines,L.intertwines]

theorem nonnegative (hb : K.NonnegativeBisectional) : L.structureJ.NonnegativeBisectional := by
  intro x u v
  rw [L.bisectional]
  exact hb _ _ _

theorem distance_lifting [PreconnectedSpace X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal) :
    (∀ u v, dist (L.proj u) (L.proj v) ≤ dist u v) ∧ RealizesDistances L.proj :=
  covering_metric L.cover L.distances (.of_metricComplete L.complete L.intrinsic)
    (.of_metricComplete hc hd)

/-- Theorem 3.3 in the lifted geometry. The covering projection, the
sheets and the metric segments are all provided by the construction. -/
theorem flat_cover [PreconnectedSpace X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {q : L.V} (hf : FlatAt n q) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n (L.proj q) d)) :
    SimplyConnectedSpace X ∧ FlatAt n (L.proj q) :=
  flat_cover_rigidity hf L.cover L.distances (.of_metricComplete hc hd)
    (L.complex.mdifferentiable one_ne_zero) (sheets_of_localDiffeomorph L.complex)
    hn hpos hsize

end KahlerLift

section Jet

variable {X : Type*} [MetricSpace X] {p : X} {A : Subalgebra ℂ (X → ℂ)}

/-- At the top growth order, discard all jet entries of that order.
The remaining map measures exactly the lower-order vanishing conditions. -/
def lowerJet (T : (Fin n →₀ ℕ) → A →ₗ[ℂ] ℂ) (p : X) (d : ℕ) :
    growthSpace A p d →ₗ[ℂ] ({b : Fin n →₀ ℕ // weight b ≤ d-1} → ℂ) where
  toFun f b := T b.val ⟨f.val,f.property.1⟩
  map_add' f g := by
    funext b
    exact map_add (T b.val) ⟨f.val,f.property.1⟩ ⟨g.val,g.property.1⟩
  map_smul' a f := by
    funext b
    exact map_smul (T b.val) a ⟨f.val,f.property.1⟩

variable {T : (Fin n →₀ ℕ) → A →ₗ[ℂ] ℂ}

/-- At least the excess over the dimension of the lower jet is realized
by functions with maximal order at the specified point. -/
theorem OrderBound.lowerJet_rank (h : OrderBound p T) (d : ℕ) :
    Module.finrank ℂ (growthSpace A p d) ≤
      N₁ n (d-1) + Module.finrank ℂ (LinearMap.ker (lowerJet T p d)) := by
  let : Module.Finite ℂ (growthSpace A p d) := h.finite d
  let : Finite {b : Fin n →₀ ℕ // weight b ≤ d-1} :=
    (Finsupp.finite_of_degree_le (σ := Fin n) (d-1)).to_subtype
  let := Fintype.ofFinite {b : Fin n →₀ ℕ // weight b ≤ d-1}
  have hr := (LinearMap.range (lowerJet T p d)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, count_monomials,
    Fintype.card_fin] at hr
  rw [← (lowerJet T p d).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right hr _

theorem OrderBound.order_of_lowerJet_kernel (h : OrderBound p T)
    {f : growthSpace A p d} (hf : f ≠ 0) (hk : f ∈ LinearMap.ker (lowerJet T p d)) :
    HasOrder T ⟨f.val,f.property.1⟩ d ∧ sInf (exponents p f.val) = (d : ℝ) := by
  refine extremal_of_lower_vanishing (d := d) h ⟨f.val,f.property.1⟩ ?_ f.property.2 ?_
  · intro he
    exact hf (Subtype.ext (congrArg (fun g : A => g.val) he))
  · intro b hb
    exact congrFun (LinearMap.mem_ker.mp hk) ⟨b,by omega⟩

end Jet

namespace Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : X}

/-- The multiplicity bound also holds on a compact residual manifold.
In this case any holomorphic function is constant. -/
theorem orderBound_complete (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (q : X) :
    OrderBound q (K.coordinates ha hd q).taylor := by
  by_cases h : CompactSpace X
  · let c := K.coordinates ha hd q
    intro f hf t ht
    by_contra! hv
    obtain ⟨M,_,hM⟩ := c.vanishing_bound (k := 1) f
      (fun b hb => hv b (by rw [show weight b = 0 by omega,Nat.cast_zero]; exact ht.1))
    have hzero : f.val q = 0 := norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
    have hh : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
    exact hf (Subtype.ext (funext fun y => (hh.apply_eq_of_compactSpace y q).trans hzero))
  let : NoncompactSpace X := not_compactSpace_iff.mp h
  exact K.orderBound ha hc hd (fun x u _ => K.sectional_nonneg hb x u) q

/-- The lower jet at any point has a kernel of dimension at least
one plus the number of degree d monomials in n minus one variables
at the first rigidity threshold. -/
theorem extremal_rank (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    (n-1+d-1).choose d + 1 ≤
      Module.finrank ℂ (LinearMap.ker (lowerJet (K.coordinates ha hd q).taylor q d)) := by
  have hr := (K.orderBound_complete ha hc hd hb q).lowerJet_rank d
  rw [← threshold_eq hn hpos,O, CheegerColding.growthSpace_center_eq _ p q] at hsize
  unfold splitThreshold at hsize
  unfold N₁ at hr
  omega

/-- At every point there is a single nonzero holomorphic function
whose vanishing order and growth degree are both exactly d.
No covering or splitting hypothesis is used. -/
theorem extremal_at_every_point (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    ∃ f : holomorphicAlgebra n (X := X), f ≠ 0 ∧ HasGrowth q d f.val ∧
      HasOrder (K.coordinates ha hd q).taylor f d ∧ sInf (exponents q f.val) = (d : ℝ) := by
  have hr := K.extremal_rank ha hc hd hb hn hpos hsize q
  let : Module.Finite ℂ (growthSpace (holomorphicAlgebra n) q d) :=
    (K.orderBound_complete ha hc hd hb q).finite d
  let V := LinearMap.ker (lowerJet (K.coordinates ha hd q).taylor q d)
  have hv : 0 < Module.finrank ℂ V := lt_of_lt_of_le (Nat.succ_pos _) hr
  obtain ⟨f,hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).mp hv
  have hne : f.val ≠ 0 := fun e => hf (Subtype.ext e)
  refine ⟨⟨f.val.val,f.val.property.1⟩,?_,f.val.property.2,
    (K.orderBound_complete ha hc hd hb q).order_of_lowerJet_kernel hne f.property⟩
  intro he
  exact hne (Subtype.ext (congrArg (fun g : holomorphicAlgebra n (X := X) => g.val) he))


/-- Theorem 1.5, upper bound only. This includes compact manifolds
and uses neither the universal cover nor Theorem 2.5. -/
theorem dimension_le_complete (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (q : X) (d : ℕ) :
    Module.finrank ℂ (O n q d) ≤ N₁ n d := by
  let c := K.coordinates ha hd q
  have ht : OrderBound q c.taylor := K.orderBound_complete ha hc hd hb q
  have hi : Function.Injective (c.jet d) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    let u : holomorphicAlgebra n (X := X) := ⟨f.val,f.property.1⟩
    have hu : u ≠ 0 := fun e =>
      hne (Subtype.ext (congrArg (fun g : holomorphicAlgebra n (X := X) => g.val) e))
    obtain ⟨b,hb,hb'⟩ := ht u hu d (HasGrowth.mem_exponents f.property.2)
    exact hb' (congrFun hf ⟨b,Nat.cast_le.mp hb⟩)
  let : Finite {b : Fin n →₀ ℕ // weight b ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := Fin n) d).to_subtype
  let := Fintype.ofFinite {b : Fin n →₀ ℕ // weight b ≤ d}
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    count_monomials,Fintype.card_fin] at hr
  exact hr

/-- An extremal realizes a homogeneous radial maximum on each sphere. -/
theorem extremal_sphere
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d) (q : X)
    (f : holomorphicAlgebra n (X := X)) (hf : f ≠ 0) (hg : HasGrowth q d f.val)
    (ho : HasOrder (K.coordinates ha hd q).taylor f d)
    (he : sInf (exponents q f.val) = (d : ℝ)) :
      0 < maxModulus q f.val 1 ∧
      (∀ x, ‖f.val x‖ ≤ maxModulus q f.val 1 * dist q x ^ d) ∧
      ∀ r : ℝ, 0 < r → maxModulus q f.val r = maxModulus q f.val 1 * r ^ d ∧
        ∃ x, dist q x = r ∧ ‖f.val x‖ = maxModulus q f.val 1 * r ^ d := by
  have hz : f.val q = 0 := by
    obtain ⟨M,_,hM⟩ := (K.coordinates ha hd q).vanishing_bound (k := 1) f
      (fun b h => ho.1 b (h.trans_le hpos))
    exact norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
  have hf' : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f.val := f.property
  let : NoncompactSpace X := by
    apply not_compactSpace_iff.mp
    intro h
    exact hf (Subtype.ext (funext fun y => (hf'.apply_eq_of_compactSpace y q).trans hz))
  let : ProperSpace X := proper_of_complete hc hd
  have hne : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have ht := K.threeCircle ha hc hd (fun x v _ => K.sectional_nonneg hb x v) q
  have hom (r : ℝ) (hr : 0 < r) :=
    extremal_maxModulus (K.coordinates ha hd q) ht f hf'.continuous hne ho
      ⟨_,hg.mem_exponents⟩ he hr
  refine ⟨maxModulus_pos ht f.property hf'.continuous hne zero_lt_one,?_,?_⟩
  · intro x
    rcases eq_or_ne q x with rfl|hx
    · simp [hz,zero_pow (show d ≠ 0 by omega)]
    have hdist := dist_pos.mpr hx
    exact ((maxModulus_spec q hf'.continuous hdist).2 x le_rfl).trans_eq (hom _ hdist)
  intro r hr
  obtain ⟨x,hx,heq⟩ := maxModulus_sphere q f.property hr
  exact ⟨hom _ hr,x,hx,heq.symm.trans (hom _ hr)⟩

/-- The extremals from the dimension inequality saturate the radial
growth bound on every sphere, with the same positive constant. -/
theorem extremal_growth_at_every_point
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : X) :
    ∃ f : holomorphicAlgebra n (X := X), f ≠ 0 ∧ HasGrowth q d f.val ∧
      HasOrder (K.coordinates ha hd q).taylor f d ∧ sInf (exponents q f.val) = (d : ℝ) ∧
      0 < maxModulus q f.val 1 ∧
      (∀ x, ‖f.val x‖ ≤ maxModulus q f.val 1 * dist q x ^ d) ∧
      ∀ r : ℝ, 0 < r → maxModulus q f.val r = maxModulus q f.val 1 * r ^ d ∧
        ∃ x, dist q x = r ∧ ‖f.val x‖ = maxModulus q f.val 1 * r ^ d := by
  obtain ⟨f,hf,hg,ho,he⟩ := K.extremal_at_every_point ha hc hd hb hn hpos hsize q
  exact ⟨f,hf,hg,ho,he,K.extremal_sphere ha hc hd hb hpos q f hf hg ho he⟩

end Liu.ParallelComplexStructure

/-- A pointed manifold of the class in Theorem 2.5. Residual factors are
allowed to be compact. The zero-dimensional case is included. -/
structure KahlerFactor (n : ℕ) where
  X : Type u
  [metric : MetricSpace X]
  [simplyConnected : SimplyConnectedSpace X]
  [realCharts : ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) X]
  [smooth : IsManifold (𝓡 (2*n)) ∞ X]
  [complexCharts : ChartedSpace (Fin n → ℂ) X]
  [complexManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  p : X
  g : RiemannianMetric (2*n) X
  D : LeviCivitaData g
  K : ParallelComplexStructure D
  compatible : K.AtlasCompatible n
  complete : MetricComplete g
  intrinsic : ∀ x y, dist x y = (g.edist x y).toReal
  nonnegative : K.NonnegativeBisectional

attribute [instance] KahlerFactor.metric KahlerFactor.simplyConnected
  KahlerFactor.realCharts KahlerFactor.smooth KahlerFactor.complexCharts
  KahlerFactor.complexManifold

namespace KahlerFactor

local notation "𝕀" k:max => 𝓘(ℂ, Fin k → ℂ)

def coords (F : KahlerFactor n) :
    AnalyticCoordinates (Fin n) (holomorphicAlgebra n) F.p :=
  F.K.coordinates F.compatible F.intrinsic F.p

theorem bound (F : KahlerFactor n) : OrderBound F.p F.coords.taylor :=
  F.K.orderBound_complete F.compatible F.complete F.intrinsic F.nonnegative F.p

/-- The order equals the infimum of real growth exponents. Positive
order excludes the constant functions. -/
def Extremal (Y : KahlerFactor m) : Prop :=
  ∃ (f : holomorphicAlgebra m (X := Y.X)) (j : ℕ), f ≠ 0 ∧ 1 ≤ j ∧
    HasOrder Y.coords.taylor f j ∧ sInf (exponents Y.p f.val) = (j : ℝ)

/-- A single holomorphic and isometric splitting. The remaining factor
again has the complete simply connected geometry of Theorem 2.5. -/
structure Split (Y : KahlerFactor.{u} m) (r : ℕ) where
  Z : KahlerFactor.{u} r
  e : (Z.X × ℂ) ≃ Y.X
  origin : e (Z.p,0) = Y.p
  metric : ∀ y z u v, dist (e (y,u)) (e (z,v)) ^ 2 = dist y z ^ 2 + dist u v ^ 2
  hol : MDifferentiable ((𝕀 r).prod 𝓘(ℂ, ℂ)) (𝕀 m) e
  inv : MDifferentiable (𝕀 m) ((𝕀 r).prod 𝓘(ℂ, ℂ)) e.symm

/-- The cited one-line theorem, restricted to dimensions at most n.
This is the remaining geometric input in the implication below. -/
def SplittingThrough (n : ℕ) : Prop :=
  ∀ m r : ℕ, m = r+1 → m ≤ n → ∀ Y : KahlerFactor.{u} m, Y.Extremal → Nonempty (Split Y r)

variable {k : ℕ}

/-- An isometric holomorphic decomposition with k Euclidean directions. -/
structure Decomposition (F : KahlerFactor.{u} n) (k : ℕ) where
  Y : KahlerFactor.{u} (n-k)
  e : (Y.X × (Fin k → ℂ)) ≃ F.X
  origin : e (Y.p,0) = F.p
  metric : ∀ y z u v, dist (e (y,u)) (e (z,v)) ^ 2 =
    dist y z ^ 2 + ∑ i, dist (u i) (v i) ^ 2
  hol : MDifferentiable ((𝕀 (n-k)).prod (𝕀 k)) (𝕀 n) e
  inv : MDifferentiable (𝕀 n) ((𝕀 (n-k)).prod (𝕀 k)) e.symm

namespace Decomposition

variable {F : KahlerFactor.{u} n}

def initial (F : KahlerFactor.{u} n) : Decomposition F 0 where
  Y := F
  e := {
    toFun := Prod.fst
    invFun := fun x => (x,0)
    left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
    right_inv := fun _ => rfl }
  origin := rfl
  metric := by intros; simp
  hol := mdifferentiable_fst
  inv := mdifferentiable_id.prodMk mdifferentiable_const

private def pack (k : ℕ) : (ℂ × (Fin k → ℂ)) ≃L[ℂ] (Fin (k+1) → ℂ) :=
  (Fin.consLinearEquiv ℂ (fun _ : Fin (k+1) => ℂ)).toContinuousLinearEquiv

/-- Compose a new one-line splitting with the previously accumulated
chart. Euclidean distances add in squares, not in the sup norm. -/
def advance (S : Decomposition F k) (T : Split S.Y (n-(k+1))) : Decomposition F (k+1) where
  Y := T.Z
  e := ((Equiv.prodCongr (Equiv.refl _) (pack k).symm.toEquiv).trans
    (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodCongr T.e (Equiv.refl _)).trans S.e)
  origin := by
    change S.e (T.e (T.Z.p,0),0) = _
    rw [T.origin,S.origin]
  metric := by
    intro y z u v
    change dist (S.e (T.e (y,u 0),fun i => u i.succ))
      (S.e (T.e (z,v 0),fun i => v i.succ)) ^ 2 = _
    rw [S.metric,T.metric,Fin.sum_univ_succ,add_assoc]
  hol := by
    let J := (𝕀 (n-(k+1))).prod (𝕀 (k+1))
    have h₁ : MDifferentiable J (𝕀 (n-(k+1)))
        (Prod.fst : T.Z.X × (Fin (k+1) → ℂ) → _) := mdifferentiable_fst
    have h₂ : MDifferentiable J (𝕀 (k+1))
        (Prod.snd : T.Z.X × (Fin (k+1) → ℂ) → _) := mdifferentiable_snd
    have hh := (mdifferentiable_iff_differentiable.mpr (pack k).symm.differentiable).comp h₂
    obtain ⟨h₃,h₄⟩ := (mdifferentiable_prod_module_iff _).mp hh
    exact S.hol.comp ((T.hol.comp (h₁.prodMk h₃)).prodMk h₄)
  inv := by
    have hh := T.inv.comp S.inv.fst
    have hp := (mdifferentiable_prod_module_iff
      (fun x : F.X => ((T.e.symm (S.e.symm x).1).2,(S.e.symm x).2))).mpr
      ⟨hh.snd,S.inv.snd⟩
    exact hh.fst.prodMk ((mdifferentiable_iff_differentiable.mpr
      (pack k).differentiable).comp hp)

/-- Recover the analytic data of Theorem 3.1 from geometric charts. -/
def product (S : Decomposition F k) : ProductCoordinates (holomorphicAlgebra n) F.p n k where
  Y := S.Y.X
  y₀ := S.Y.p
  B := holomorphicAlgebra (n-k)
  T := S.Y.coords.taylor
  bound := S.Y.bound
  chart := (Equiv.prodCongr (Equiv.refl _)
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => ℂ)).toEquiv).trans S.e
  center := S.origin
  baseDist y := by
    change dist (S.e (S.Y.p,0)) (S.e (y,0)) = dist S.Y.p y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, S.metric]
    simp
  fiberDist y z w := by
    change dist (S.e (y,z.ofLp)) (S.e (y,w.ofLp)) = dist z w
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, S.metric, EuclideanSpace.dist_sq_eq]
    simp
  fiberDifferentiable f hf y := by
    have hh : MDifferentiable (𝕀 n) 𝓘(ℂ, ℂ) f := hf
    exact mdifferentiable_iff_differentiable.mp
      (hh.comp (S.hol.comp (mdifferentiable_const.prodMk mdifferentiable_id)))
  baseHolomorphic f hf z := by
    have hh : MDifferentiable (𝕀 n) 𝓘(ℂ, ℂ) f := hf
    exact hh.comp (S.hol.comp (mdifferentiable_id.prodMk mdifferentiable_const))
  zeroDimensional h := point_of_dimension_zero (X := S.Y.X) (n := n-k) (by omega)

/-- Step preceding the use of Theorem 2.5 in Theorem 3.1. -/
theorem residual_extremal (S : Decomposition F k) (hk : k < n) (hd : 1 ≤ d)
    (h : splitThreshold n k d + 1 ≤ Module.finrank ℂ (O n F.p d)) :
    S.Y.Extremal :=
  S.product.hasExtremal_of_dim hk hd h

/-- Theorem 3.1 conditional only on the cited one-line splitting. -/
theorem theorem_3_1_of_splitting (S : Decomposition F k) (hk : k < n) (hd : 1 ≤ d)
    (h : splitThreshold n k d + 1 ≤ Module.finrank ℂ (O n F.p d))
    (split : SplittingThrough.{u} n) :
    ∃ T : Split S.Y (n-(k+1)), ∃ S' : Decomposition F (k+1), S'.Y = T.Z := by
  obtain ⟨T⟩ := split (n-k) (n-(k+1)) (by omega) (by omega) S.Y
    (S.residual_extremal hk hd h)
  exact ⟨T,S.advance T,rfl⟩

theorem flat (S : Decomposition F n) : FlatAt n F.p := by
  obtain ⟨e,hi,he,hc,_⟩ := flat_chart_of_full_splitting S.product
  let E : EuclideanSpace ℂ (Fin n) ≃ᵢ F.X := ⟨e,hi⟩
  refine ⟨E,he,?_,?_⟩
  · have hh : (fun z : Fin n → ℂ => E (WithLp.toLp 2 z)) =
        (fun z => S.e (S.Y.p,z)) := funext fun z => hc (WithLp.toLp 2 z)
    rw [hh]
    exact S.hol.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  have hh : (fun x => WithLp.ofLp (E.symm x)) = fun x => (S.e.symm x).2 := by
    funext x
    obtain ⟨z,rfl⟩ := E.surjective x
    rw [E.symm_apply_apply,show E z = S.e (S.Y.p,z.ofLp) from hc z,S.e.symm_apply_apply]
  rw [hh]
  exact S.inv.snd

end Decomposition

/-- Corollary 3.2 with only Theorem 2.5 as an external input. -/
theorem flat_of_splitting (F : KahlerFactor.{u} n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n F.p d))
    (split : SplittingThrough.{u} n) : FlatAt n F.p := by
  have hi (k : ℕ) (hk : k ≤ n) : Nonempty (Decomposition F k) := by
    induction k with
    | zero => exact ⟨Decomposition.initial F⟩
    | succ k ih =>
      obtain ⟨S⟩ := ih (by omega)
      have hs := S.theorem_3_1_of_splitting hk hpos
        ((Nat.add_le_add_right (threshold_le hk hpos) 1).trans hsize) split
      exact ⟨hs.choose_spec.choose⟩
  exact (hi n le_rfl).elim Decomposition.flat

end KahlerFactor

section FirstRigidity

variable {X : Type u} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {p : X}

namespace KahlerLift

variable {K : ParallelComplexStructure D} (L : KahlerLift n K)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- Pullback along the constructed covering gives the dimension comparison
of Lemma 2.6 for any choice of a point upstairs. -/
theorem dimension_le (hb : K.NonnegativeBisectional) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (q : L.V) (d : ℕ) :
    Module.finrank ℂ (O n (L.proj q) d) ≤ Module.finrank ℂ (O n q d) := by
  let : Module.Finite ℂ (O n q d) :=
    (L.structureJ.orderBound_complete L.compatible L.complete L.intrinsic
      (L.nonnegative hb) q).finite d
  have hg (f : X → ℂ) (hf : f ∈ holomorphicAlgebra n) :
      f ∘ L.proj ∈ holomorphicAlgebra n :=
    (show MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f from hf).comp
      (L.complex.mdifferentiable one_ne_zero)
  exact LinearMap.finrank_le_finrank_of_injective
    (pullback_injective _ _ L.proj (L.proj q) q d rfl
      ((L.distance_lifting hc hd).1 q) hg L.onto)

end KahlerLift

namespace Liu.ParallelComplexStructure

variable (K : ParallelComplexStructure D)

/-- Theorem 1.6 from Theorem 2.5. All the covering geometry, including
the metric and the analytic order estimates on residual factors, is
constructed from the source hypotheses. -/
theorem theorem_1_6_of_splitting
    (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (split : KahlerFactor.SplittingThrough.{u} n)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p := by
  subst m
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  obtain ⟨q,rfl⟩ := L.onto p
  let F : KahlerFactor.{u} n := {
    X := L.V
    p := q
    g := L.G
    D := L.connection
    K := L.structureJ
    compatible := L.compatible
    complete := L.complete
    intrinsic := L.intrinsic
    nonnegative := L.nonnegative hb }
  have hf : FlatAt n q :=
    F.flat_of_splitting hpos (hsize.trans (L.dimension_le hb hc hd q d)) split
  exact L.flat_cover hc hd hf hn hpos ((Nat.add_le_add_right (third_le_second hn hpos) 1).trans hsize)

/-- The sharp dimension bound, its equality case, and the first
rigidity gap. The only external implication is the cited Theorem 2.5. -/
theorem dimension_gap_of_splitting
    (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (split : KahlerFactor.SplittingThrough.{u} n) (p : X) :
    Module.finrank ℂ (O n p d) ≤ N₁ n d ∧
    (Module.finrank ℂ (O n p d) = N₁ n d ↔ FlatAt n p) ∧
    (¬FlatAt n p → Module.finrank ℂ (O n p d) ≤ N₂ n d) := by
  have hflat := fun h => (K.theorem_1_6_of_splitting ha hdim hc hd hb hn hpos split
    (p := p) h).2
  have hlt := second_lt_first hn hpos
  have hgap : ¬FlatAt n p → Module.finrank ℂ (O n p d) ≤ N₂ n d :=
    fun h => le_of_not_gt (fun hh => h (hflat hh))
  exact ⟨K.dimension_le_complete ha hc hd hb p d,
    ⟨fun h => hflat (by omega),fun h => h.dimension d⟩,hgap⟩

end Liu.ParallelComplexStructure
end FirstRigidity

end KahlerRigidity
