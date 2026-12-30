import KahlerRigidity.CoverLift
import KahlerRigidity.CheegerColding.MaximalVolume
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Packing

/-!
# Volume multiplicity and finite universal coverings

Lift a single minimizing segment from each of several points of one
fiber. Distinct lifts have distinct endpoints and the local isometry
preserves their lengths. Integrating the fiber bound and applying
Bishop–Gromov comparison upstairs bounds the number of sheets.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open Set Filter PoincareMT MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology ENNReal

namespace KahlerRigidity

open CheegerColding

namespace KahlerLift

variable {m n d k : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g}
    {K : Liu.ParallelComplexStructure D} (L : KahlerLift n K)

/-- A common minimizing segment can be lifted from all chosen points
of its starting fiber without any collision of the endpoints. -/
theorem lift_endpoints [PreconnectedSpace X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {p : X} {a : Fin k → L.V} (hi : Function.Injective a) (ha : ∀ i, L.proj (a i) = p)
    (q : X) : ∃ b : Fin k → L.V, Function.Injective b ∧
      ∀ i, dist (a i) (b i) ≤ dist p q ∧ L.proj (b i) = q := by
  obtain ⟨c,h₀,h₁,hc⟩ := HasSegments.of_metricComplete hc hd p q
  have h (i : Fin k) : ∃ f : C(ℝ,L.V), f 0 = a i ∧ L.proj ∘ f = c :=
    (L.cover.existsUnique_continuousMap_lifts c 0 (a i) ((ha i).trans h₀.symm)).exists
  choose F hF hproj using h
  refine ⟨fun i => F i 1,?_,fun i => ⟨?_,(congrFun (hproj i) 1).trans h₁⟩⟩
  · intro i j he
    have he' := L.cover.eq_of_comp_eq (F i).continuous (F j).continuous
      ((hproj i).trans (hproj j).symm) 1 he
    exact hi ((hF i).symm.trans ((congrFun he' 0).trans (hF j)))
  rw [← hF i]
  apply endpoint_estimate
  intro t
  filter_upwards [((F i).continuous.tendsto t).eventually (L.distances (F i t))]
    with s hs
  rw [← hs,show L.proj (F i t) = c t from congrFun (hproj i) t,
    show L.proj (F i s) = c s from congrFun (hproj i) s]
  exact hc t s

section Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L.V] [BorelSpace L.V]

/-- The contraction of normalized Hausdorff measure uses just the
nonexpansion of the projection in the two intrinsic distances. -/
theorem volume_image_le (s : Set L.V) :
    g.volumeMeasure (L.proj '' s) ≤ L.G.volumeMeasure s := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : L.V → Type _) :=
    ⟨L.G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : L.V → Type _) :=
    ⟨⟨L.G.inner,L.G.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace L.V := EMetricSpace.ofRiemannianMetric (𝓡 m) L.V
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨⟨g.inner,g.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric (𝓡 m) X
  have hl : LipschitzWith 1 L.proj := by
    intro x y
    rw [ENNReal.coe_one,one_mul]
    exact L.G.edist_map_le_of_metric_pullback g L.real.contMDiff L.inner x y
  have h := hl.hausdorffMeasure_image_le (Nat.cast_nonneg m) s
  rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at h
  change μHE[m] (L.proj '' s) ≤ μHE[m] s
  rw [Measure.euclideanHausdorffMeasure_def,Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply,Measure.smul_apply,ENNReal.smul_def,ENNReal.smul_def,
    smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right h _

/-- The multiplicity inequality applies to arbitrary measurable regions,
without assuming a finite number of sheets. -/
theorem volume_multiplicity {U : Set L.V} {S : Set X}
    (hU : MeasurableSet U) (hS : MeasurableSet S)
    (hl : ∀ y ∈ S, ∃ a : Fin k → L.V, Function.Injective a ∧
      ∀ i, a i ∈ U ∧ L.proj (a i) = y) :
    (k : ℝ≥0∞) * g.volumeMeasure S ≤ L.G.volumeMeasure U := by
  let _ : ProperSpace L.V := Liu.proper_of_complete L.complete L.intrinsic
  have hi (x : L.V) (_hx : x ∈ U) : ∃ V ∈ 𝓝 x, InjOn L.proj V := by
    obtain ⟨e,he,heq⟩ := L.cover.isLocalHomeomorph x
    rw [heq]
    exact ⟨_,e.open_source.mem_nhds he,e.injOn⟩
  obtain ⟨P,hP,hdis,hcov,hinj⟩ := exists_measurable_injOn_partition hU hi
  have hm (i : ℕ) := (hP i).image_of_continuousOn_injOn
    L.cover.continuous.continuousOn (hinj i)
  refine (mul_measure_le_tsum_injective_image _ hS P hcov.ge hinj hm hl).trans ?_
  rw [← hcov,measure_iUnion hdis hP]
  exact ENNReal.tsum_le_tsum fun i => L.volume_image_le (P i)

theorem volume_ball_multiplicity [PreconnectedSpace X]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {p : X} {a : Fin k → L.V} (hi : Function.Injective a) (ha : ∀ i, L.proj (a i) = p)
    {z : L.V} {A : ℝ} (hz : ∀ i, dist (a i) z ≤ A) (R : ℝ) :
    (k : ℝ≥0∞) * g.volumeMeasure (ball p R) ≤ L.G.volumeMeasure (ball z (R + A)) := by
  refine L.volume_multiplicity measurableSet_ball measurableSet_ball ?_
  intro y hy
  obtain ⟨b,hb,h⟩ := L.lift_endpoints hc hd hi ha y
  refine ⟨b,hb,fun i => ⟨?_,(h i).2⟩⟩
  refine mem_ball.mpr ((dist_triangle _ (a i) _).trans_lt (add_lt_add_of_lt_of_le ?_ (hz i)))
  rw [dist_comm]
  exact (h i).1.trans_lt (by simpa only [mem_ball,dist_comm] using hy)

/-- The asymptotic multiplicity bound uses the exact constant.
The extra radius needed to contain a finite set of lifts has negligible
relative size as the observation radius tends to infinity. -/
theorem multiplicity_bound [PreconnectedSpace X] (hm : 1 ≤ m) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    {p : X} {c : ℝ} (hvol : ∀ r : ℝ, 0 < r → c * r^(2*n) ≤ (g.volumeMeasure (ball p r)).toReal)
    {a : Fin k → L.V} (hi : Function.Injective a) (ha : ∀ i, L.proj (a i) = p)
    (z : L.V) {R : ℝ} (hR : 0 < R) :
    (k : ℝ) * c ≤ volumeRatio L.G.volumeMeasure n z R := by
  let μ := L.G.volumeMeasure
  have hf := volume_ball_ne_top L.complete L.intrinsic
  have hbg := (measureContraction_of_ricci L.connection hm hdim L.complete L.intrinsic
    (L.structureJ.ricci_nonneg (L.nonnegative hb))).bishopGromov hf z
  obtain ⟨B,hB⟩ := (finite_range (fun i => dist (a i) z)).bddAbove
  let A := max B 0
  have hA : 0 ≤ A := le_max_right _ _
  have hz (i : Fin k) : dist (a i) z ≤ A :=
    (hB (mem_range_self i)).trans (le_max_left _ _)
  let C := volumeRatio μ n z R
  have hlim : Tendsto (fun r : ℝ => C * (1 + A/r)^(2*n)) atTop (𝓝 C) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds (x:=A) |>.div_atTop tendsto_id)
    simpa using (h.pow (2*n)).const_mul C
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  have ht := hR.trans_le hr
  have hu := ht.trans_le (le_add_of_nonneg_right hA)
  have hb' := ENNReal.toReal_mono (hf z _ hu)
    (L.volume_ball_multiplicity hc hd hi ha hz r)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hb'
  have hbg' : (μ (ball z (r+A))).toReal ≤ C * (r+A)^(2*n) :=
    (div_le_iff₀ (pow_pos hu _)).mp (hbg hR hu (hr.trans (le_add_of_nonneg_right hA)))
  apply le_of_mul_le_mul_right _ (pow_pos ht (2*n))
  rw [mul_assoc,mul_assoc,← mul_pow,show (1 + A/r)*r = r+A by field_simp]
  exact (mul_le_mul_of_nonneg_left (hvol r ht) (Nat.cast_nonneg k)).trans (hb'.trans hbg')

end Volume

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem proper_of_finite_fiber
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {p : X} (hfin : (L.proj ⁻¹' {p}).Finite) : IsProperMap L.proj := by
  let _ : ProperSpace L.V := Liu.proper_of_complete L.complete L.intrinsic
  refine isProperMap_iff_isCompact_preimage.mpr ⟨L.cover.continuous,fun S hs => ?_⟩
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp hs.isBounded
  refine (hfin.isCompact_biUnion (fun y _ => isCompact_closedBall y R)).of_isClosed_subset
    (hs.isClosed.preimage L.cover.continuous) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := (L.distance_lifting hc hd).2 x p
  exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (he.trans_le (mem_closedBall.mp (hR hx)))⟩

/-- Maximal volume growth forces a finite-sheeted universal covering. -/
theorem proper_of_maximal_growth (hm : 1 ≤ m) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : MaximalVolumeGrowth g.volumeMeasure n) :
    IsProperMap L.proj := by
  let _ : MeasurableSpace L.V := borel L.V
  let _ : BorelSpace L.V := ⟨rfl⟩
  obtain ⟨p,c,hc',hvol⟩ := hv
  obtain ⟨z,hz⟩ := L.onto p
  refine L.proper_of_finite_fiber hc hd (p:=p) ?_
  by_contra h
  let e := Set.Infinite.natEmbedding (L.proj ⁻¹' {p}) h
  obtain ⟨k,hk⟩ := exists_nat_gt (volumeRatio L.G.volumeMeasure n z 1 / c)
  let a : Fin k → L.V := fun i => (e i.val).val
  have hi : Function.Injective a := fun i j h =>
    Fin.ext (e.injective (Subtype.ext h))
  exact ((div_lt_iff₀ hc').mp hk).not_ge
    (L.multiplicity_bound hm hdim hc hd hb hvol hi (fun i => (e i.val).property) z one_pos)

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
theorem finite_fiber_of_proper (hp : IsProperMap L.proj) (p : X) :
    (L.proj ⁻¹' {p}).Finite :=
  (hp.isCompact_preimage isCompact_singleton).finite
    (IsDiscrete.of_openPartialHomeomorph L.proj (Subset.rfl)
      (fun x _ => by
        obtain ⟨e,hx,he⟩ := L.cover.isLocalHomeomorph x
        exact ⟨e,hx,he.symm⟩))

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
/-- On a simply connected covering the endpoint of a lifted loop
determines its homotopy class. -/
theorem monodromy_injective {p : X} (e : L.proj ⁻¹' {p}) :
    Function.Injective (fun γ : FundamentalGroup X p => L.cover.monodromy γ e) := by
  intro γ δ he
  change L.cover.monodromy γ e = L.cover.monodromy δ e at he
  have hγ := L.cover.map_liftPathQuotient γ e
  have hδ := L.cover.map_liftPathQuotient δ e
  generalize L.cover.liftPathQuotient γ e = Γ at hγ
  generalize L.cover.liftPathQuotient δ e = Δ at hδ
  revert hγ Γ
  rw [he]
  intro Γ hγ
  rw [Subsingleton.elim Γ Δ] at hγ
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq (γ:=γ) e.2
    (L.cover.monodromy δ e).2).symm.trans ((heq_of_eq (hγ.symm.trans hδ)).trans
      (Path.Homotopic.Quotient.cast_heq ..)))

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
theorem finite_fundamental_group_of_proper (hp : IsProperMap L.proj) (p : X) :
    Finite (FundamentalGroup X p) := by
  obtain ⟨x,hx⟩ := L.onto p
  let _ := (L.finite_fiber_of_proper hp p).to_subtype
  exact Finite.of_injective _ (L.monodromy_injective (p:=p) ⟨x,hx⟩)

/-- Maximal growth lifts to the universal covering, including the
same lower volume constant at every lift of the chosen center. -/
theorem maximal_growth_lift [MeasurableSpace L.V] [BorelSpace L.V]
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hv : MaximalVolumeGrowth g.volumeMeasure n) : MaximalVolumeGrowth L.G.volumeMeasure n := by
  obtain ⟨p,c,hc',hvol⟩ := hv
  obtain ⟨z,hz⟩ := L.onto p
  refine ⟨z,c,hc',fun R hR => (hvol R hR).trans
    (ENNReal.toReal_mono (volume_ball_ne_top L.complete L.intrinsic _ _ hR) ?_)⟩
  refine (measure_mono ?_).trans (L.volume_image_le (ball z R))
  intro y hy
  obtain ⟨x,hx,he⟩ := (L.distance_lifting hc hd).2 z y
  refine ⟨x,mem_ball.mpr ?_,hx⟩
  rw [dist_comm,he,hz,dist_comm]
  exact mem_ball.mp hy

end KahlerLift

namespace Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

theorem finite_fundamental_group_of_maximal_growth
    (ha : K.AtlasCompatible n) (hm : 1 ≤ m) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : MaximalVolumeGrowth g.volumeMeasure n) (p : X) :
    Finite (FundamentalGroup X p) := by
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  exact L.finite_fundamental_group_of_proper
    (L.proper_of_maximal_growth hm hdim hc hd hb hv) p

end Liu.ParallelComplexStructure

end KahlerRigidity
