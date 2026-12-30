import KahlerRigidity.UniformCoverVolume
import KahlerRigidity.UniformCoverPacking
import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# Reduction of Theorem 1.9 to simply connected manifolds

Maximal volume growth gives a finite universal covering. On a contractible
cover, a finite-order deck transformation is excluded by the cyclic
cochain obstruction and the Bishop–Gromov packing bound. Consequently
the complex coordinates on a uniformized cover descend to the base.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Filter PoincareMT MeasureTheory Metric Function
open scoped Manifold ContDiff Bundle Topology ENNReal

namespace KahlerRigidity

open CheegerColding

namespace KahlerLift

variable {m n d k : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g}
    {K : Liu.ParallelComplexStructure D} (L : KahlerLift n K)

theorem deck_nonexpanding {T : L.V → L.V} (ht : Continuous T) (he : L.proj ∘ T = L.proj)
    (x y : L.V) : dist (T x) (T y) ≤ dist x y := by
  obtain ⟨c,h₀,h₁,hc⟩ := HasSegments.of_metricComplete L.complete L.intrinsic x y
  let F : C(ℝ,L.V) := ⟨T ∘ c,ht.comp c.continuous⟩
  have h : dist (F 0) (F 1) ≤ dist x y := by
    apply endpoint_estimate
    intro t
    filter_upwards [(F.continuous.tendsto t).eventually (L.distances (F t)),
      (c.continuous.tendsto t).eventually (L.distances (c t))] with s hs hs'
    rw [← hs,show L.proj (F t) = L.proj (c t) from congrFun he _,
      show L.proj (F s) = L.proj (c s) from congrFun he _,hs']
    exact hc t s
  change dist (T (c 0)) (T (c 1)) ≤ _ at h
  rwa [h₀,h₁] at h

theorem deck_lift {x y : L.V} (h : L.proj x = L.proj y) :
    ∃ T : L.V → L.V, Continuous T ∧ L.proj ∘ T = L.proj ∧ T x = y := by
  let _ : LocallyPathConnectedSpace L.V :=
    ChartedSpace.locallyPathConnectedSpace (Fin n → ℂ) L.V
  let projectionMap : C(L.V,X) := ⟨L.proj,L.cover.continuous⟩
  obtain ⟨T,⟨hx,ht⟩,_⟩ := L.cover.existsUnique_continuousMap_lifts projectionMap x y h.symm
  exact ⟨T,T.continuous,ht,hx⟩

theorem deck_isometry {T : L.V → L.V} (ht : Continuous T) (he : L.proj ∘ T = L.proj) :
    Isometry T := by
  obtain ⟨x⟩ := (inferInstance : Nonempty L.V)
  obtain ⟨S,hs,hs',hsx⟩ := L.deck_lift (x:=T x) (y:=x) (congrFun he x)
  have hinv : S ∘ T = id :=
    L.cover.eq_of_comp_eq (hs.comp ht) continuous_id
      (by rw [← comp_assoc,hs',he,comp_id]) x hsx
  refine Isometry.of_dist_eq fun y z => le_antisymm (L.deck_nonexpanding ht he y z) ?_
  simpa only [show S (T y) = y from congrFun hinv y,show S (T z) = z from congrFun hinv z]
    using L.deck_nonexpanding hs hs' (T y) (T z)

/-- A finite-sheeted universal covering with contractible total space
and nonnegative bisectional curvature has just one sheet. -/
theorem injective_of_contractible [ContractibleSpace L.V] (hm : 1 ≤ m) (hdim : m = 2*n)
    (hb : K.NonnegativeBisectional) (hproper : IsProperMap L.proj) : Injective L.proj := by
  let _ : MeasurableSpace L.V := borel L.V
  let _ : BorelSpace L.V := ⟨rfl⟩
  have hf := volume_ball_ne_top L.complete L.intrinsic
  have hbg := (measureContraction_of_ricci L.connection hm hdim L.complete L.intrinsic
    (L.structureJ.ricci_nonneg (L.nonnegative hb))).bishopGromov hf
  intro x y hxy
  obtain ⟨T,ht,he,hx⟩ := L.deck_lift hxy
  have hproj (i : ℕ) : L.proj ∘ T^[i] = L.proj := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ',← comp_assoc,he,ih]
  have h : T = id := by
    apply CoverCochain.trivial_isometry hbg hf (volume_ball_pos (g:=L.G)) (L.deck_isometry ht he)
    · intro z
      refine (L.finite_fiber_of_proper hproper (L.proj z)).subset ?_
      rintro _ ⟨i,rfl⟩
      exact congrFun (hproj i) z
    intro i z hz
    exact L.cover.eq_of_comp_eq (ht.iterate i) continuous_id (hproj i) z hz
  exact (congrFun h x).symm.trans hx

variable [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem contractible_base [ContractibleSpace L.V] (hm : 1 ≤ m) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : MaximalVolumeGrowth g.volumeMeasure n) :
    ContractibleSpace X := by
  have hi := L.injective_of_contractible hm hdim hb (L.proper_of_maximal_growth hm hdim hc hd hb hv)
  let H := (Equiv.ofBijective L.proj ⟨hi,L.onto⟩).toHomeomorphOfContinuousOpen
    L.cover.continuous L.complex.isOpenMap
  exact H.symm.contractibleSpace

/-- Descent of uniformization uses the biholomorphic type upstairs.
No metric rigidity or compatibility of the coordinates with the deck
group is required. -/
theorem uniformization_descent (hm : 1 ≤ m) (hdim : m = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : MaximalVolumeGrowth g.volumeMeasure n)
    (hu : BiholomorphicToSpace n L.V) :
    SimplyConnectedSpace X ∧ BiholomorphicToSpace n X := by
  obtain ⟨e,he,he'⟩ := hu
  let u : L.V ≃ₜ (Fin n → ℂ) := Homeomorph.mk e he.continuous he'.continuous
  let _ : ContractibleSpace L.V := u.contractibleSpace
  have hi := L.injective_of_contractible hm hdim hb (L.proper_of_maximal_growth hm hdim hc hd hb hv)
  let H := (Equiv.ofBijective L.proj ⟨hi,L.onto⟩).toHomeomorphOfContinuousOpen
    L.cover.continuous L.complex.isOpenMap
  let _ : ContractibleSpace X := H.symm.contractibleSpace
  have hH : MDifferentiable 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,Fin n → ℂ) H.symm := by
    apply holomorphic_lift (sheets_of_localDiffeomorph L.complex) H.symm.continuous
    rw [show L.proj ∘ H.symm = id from funext (fun z => H.apply_symm_apply z)]
    exact mdifferentiable_id
  exact ⟨inferInstance,H.symm.toEquiv.trans e,he.comp hH,
    (L.complex.mdifferentiable one_ne_zero).comp he'⟩

end KahlerLift

namespace Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}
    (K : ParallelComplexStructure D) {p : X}

/-- The numerical hypothesis of Theorem 1.9 forces a finite fundamental
group in all dimensions. -/
theorem finite_fundamental_group_of_threshold
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (x : X) :
    Finite (FundamentalGroup X x) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  exact K.finite_fundamental_group_of_maximal_growth ha (Nat.succ_pos _) hdim hc hd hb
    (K.theorem_1_8 ha hdim hc hd hb hsize) x

/-- A contractible universal covering suffices for simple connectivity
of a manifold satisfying the polynomial dimension threshold. -/
theorem simply_connected_of_contractible_cover
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (L : KahlerLift n K) (hu : ContractibleSpace L.V) :
    SimplyConnectedSpace X := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : ContractibleSpace X := L.contractible_base (Nat.succ_pos _) hdim hc hd hb
    (K.theorem_1_8 ha hdim hc hd hb hsize)
  infer_instance

/-- It suffices to uniformize the simply connected lift with exactly the
same dimension bound, order and curvature hypotheses as the original
manifold. -/
theorem theorem_1_9_of_simply_connected_lift
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hu : ∀ (L : KahlerLift n K) (q : L.V), L.proj q = p →
      N₃ n d + 1 ≤ Module.finrank ℂ (O n q d) → BiholomorphicToSpace n L.V) :
    SimplyConnectedSpace X ∧ BiholomorphicToSpace n X := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  obtain ⟨q,rfl⟩ := L.onto p
  exact L.uniformization_descent (Nat.succ_pos _) hdim hc hd hb
    (K.theorem_1_8 ha hdim hc hd hb hsize)
    (hu L q rfl (hsize.trans (L.dimension_le hb hc hd q d)))

end Liu.ParallelComplexStructure

end KahlerRigidity
