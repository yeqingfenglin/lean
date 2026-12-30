import RigidityCompactness

/-! Interface tests for the application and the geometric input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding
open _root_.CheegerColding.KahlerBridge
open _root_.CheegerColding.BlowDown (NormalizedLimit EuclideanDiagonal unitVolume)

variable {m n d j : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/- The geometric input has no assumption on holomorphic dimension.
The displayed limit is independent of growth order and can be used
at every positive radius, with moving centers and radii. -/
omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
example
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ j < 2*n, ∃ B : BlowDown X (0 : Flat j), Collapsing B g.volumeMeasure n ∧
      B.WeakVolume g.volumeMeasure B.coordinates ∧
      ∀ z : Flat j, ∀ R : ℝ, 0 < R → ∀ q : ℕ → X,
        Tendsto (fun i => dist (q i) (B.sample i z) / B.scale i) atTop (𝓝 0) →
        ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 R) →
        Tendsto (fun i => g.volumeMeasure.real (ball (q i) (B.scale i * s i)) /
          g.volumeMeasure.real (ball (B.center i) (B.scale i))) atTop (𝓝 (R^j)) := by
  obtain ⟨k,hk,B,hc',H,hw⟩ := K.collapsed_measured_limit hdim hc hd hb p hneg
  refine ⟨k,hk,B,hc',hw,fun z R hR q hq s hs => ?_⟩
  rw [← _root_.CheegerColding.BlowDown.unitVolume_ball z hR]
  exact H.balls z R hR q hq s hs

/- No regular point, Euclidean volume, limit family, scalar stability,
or noncompactness assumption needs to be supplied by the caller. -/
example
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R →
      c * R^(2*n) ≤ (g.volumeMeasure (ball q R)).toReal :=
  K.theorem_1_8_via_compactness ha hdim hc hd hb hsize

/- The same theorem through the conjugate intersection and the
mixed limit, with identical assumptions. -/
example
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R →
      c * R^(2*n) ≤ (g.volumeMeasure (ball q R)).toReal :=
  K.theorem_1_8_section_four ha hdim hc hd hb hsize

open KahlerRigidity.CheegerColding.MixedLimit

/- Varying source spaces on a fixed rescaled manifold. The dimension,
degree, two slice equations and the approximating functions are tested. -/
example [NoncompactSpace X] {k r : ℕ} (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : Flat k)) (p : X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] Flat k)
      (W : Submodule ℂ (MvPolynomial (Fin (k-n) ⊕ Fin (2*n-k)) ℂ)),
      Module.finrank ℂ W = r ∧
      ∀ Q ∈ W, Q.totalDegree ≤ d ∧
        (∀ y, Differentiable ℂ (fun z => mixedEval z y Q)) ∧
        (∀ z, InnerProductSpace.HarmonicOnNhd (fun y => mixedEval z y Q) Set.univ) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          TendstoLocallyUniformly (fun i w => f i (B.sample (φ i) (T w)))
            (fun w => mixedEval w.fst w.snd Q) atTop :=
  K.mixed_polynomial_limit ha hdim hc hd hb hk hk' B p V hV hr

/- The uniformization result used by the paper takes only a ball
volume bound in addition to the complete Kähler hypotheses. -/
example
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : ∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
      c * r^(2*n) ≤ (g.volumeMeasure (ball q r)).toReal) :
    ∃ e : X ≃ (Fin n → ℂ),
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm :=
  K.uniformization_of_maximal_volume_growth ha hdim hc hd hb hvol

/- The conclusion of Theorem 1.9 is a bijection with holomorphic
forward and inverse maps. No geometric limit, weighted solve or
uniformization assumption is supplied. -/
example {l : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin l)) Y] [IsManifold (𝓡 l) ∞ Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
    {G : RiemannianMetric l Y} {D₀ : LeviCivitaData G} (J : ParallelComplexStructure D₀)
    {q : Y}
    (ha : J.AtlasCompatible n)
    (hc : MetricComplete G) (hd : ∀ x y, dist x y = (G.edist x y).toReal)
    (hb : J.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n q d)) :
    ∃ e : Y ≃ (Fin n → ℂ),
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm :=
  J.theorem_1_9 ha hc hd hb hsize

/- Lemmas 4.1 and 4.3. The isometry acts on the real limit functions
themselves, with a common subsequence even for the squares. -/
open PaperMixed in
example [NoncompactSpace X] {k r : ℕ}
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat k)) (q : ℕ → X)
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n (q i) d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Submodule ℂ (Flat k → ℂ),
      Module.finrank ℂ W = r ∧ W ≤ harmonicSpace k d ∧
      (∀ u ∈ W, u^2 ∈ harmonicSpace k (2*d) ∧
        ∃ f : ℕ → X → ℂ, (∀ i, f i ∈ V (φ i)) ∧
          (∀ i, (f i)^2 ∈ O n (q (φ i)) (2*d)) ∧
          ∀ S : Set (Flat k), IsCompact S →
            TendstoUniformlyOn (fun i z => f i (B.sample (φ i) z)) u atTop S ∧
            TendstoUniformlyOn (fun i z => (f i (B.sample (φ i) z))^2) (u^2) atTop S) ∧
      (n+1 ≤ k → k < 2*n →
        ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] Flat k, ∀ u ∈ W,
          (fun z y => u (T (WithLp.toLp 2 (z,y)))) ∈ mixedSpace (k-n) (2*n-k) d ∧
          (fun z y => (u (T (WithLp.toLp 2 (z,y))))^2) ∈ mixedSpace (k-n) (2*n-k) (2*d)) := by
  obtain ⟨φ,hφ,W,hW,hw,hf,ht⟩ := K.lemma_4_1_and_4_3 ha hdim hc hd hb B q V hV hr
  refine ⟨φ,hφ,W,hW,hw,?_,?_⟩
  · intro u hu
    obtain ⟨hs,f,h₁,h₂,h₃,h₄⟩ := hf u hu
    exact ⟨hs,f,h₁,h₂,fun S hS => ⟨h₃.compact S hS,h₄.compact S hS⟩⟩
  intro hk hk'
  obtain ⟨T,hT⟩ := ht hk hk'
  exact ⟨T,fun u hu => ⟨(hT u hu).1,(hT u hu).2.1⟩⟩

/- Section 4.1. It suffices to have one order above the cutoff. -/
example (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ q : X,
      c * (d : ℝ)^n ≤ (Module.finrank ℂ (O n q d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n :=
  K.theorem_1_7_paper ha (K.real_dimension_of_atlas ha (Classical.choice inferInstance)) hc hd hb

/- The sharp bounds use a single manifold. No dimension conversion,
comparison result, covering map or choice of a limit is supplied. -/
example {l : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin l)) Y] [IsManifold (𝓡 l) ∞ Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
    {G : RiemannianMetric l Y} {D₀ : LeviCivitaData G} (J : ParallelComplexStructure D₀)
    (ha : J.AtlasCompatible n) (hc : MetricComplete G)
    (hd : ∀ x y, dist x y = (G.edist x y).toReal)
    (hb : J.NonnegativeBisectional) (hpos : 1 ≤ d) (q : Y) :
    Module.finrank ℂ (O n q d) ≤ (n+d).choose d ∧
    (Module.finrank ℂ (O n q d) = (n+d).choose d ↔ FlatAt n q) ∧
    ((n+d).choose d - (n+d-2).choose (d-1) + 1 ≤ Module.finrank ℂ (O n q d) →
      SimplyConnectedSpace Y ∧ FlatAt n q) ∧
    ((n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n q d) →
      (∃ y : Y, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
        c * r^(2*n) ≤ (G.volumeMeasure (ball y r)).toReal) ∧
      (∃ e : Y ≃ (Fin n → ℂ), MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e ∧
        MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm)) :=
  J.rigidity_theorems ha hc hd hb hpos q

/- The compact factor is biholomorphic to the space of lines in ℂ². -/
open ProjectiveCharts KahlerRigidity.CompactFactor.ProjectiveLine in
example :
    ∃ e : OnePoint ℂ ≃ Projectivization ℂ (Fin 2 → ℂ),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 1 → ℂ) e ∧
      MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) e.symm :=
  projective_line_equivalence

/- The three minimal sufficient bounds in positive dimension. -/
example (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsLeast {k : ℕ | ForcesFlat n d k} ((n+d).choose d - (n+d-2).choose (d-1) + 1) ∧
    IsLeast {k : ℕ | ForcesMaximalVolume n d k} ((n-1+d).choose d + 1) ∧
    IsLeast {k : ℕ | ForcesBiholomorphism n d k} ((n-1+d).choose d + 1) :=
  sharp_thresholds hn hd

/- The first rigidity implication with the quantifiers in §1.1. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (h : ∃ d : ℕ, 1 ≤ d ∧ (n+d).choose d - (n+d-2).choose (d-1) + 1 ≤
      Module.finrank ℂ (O n p d)) :
    SimplyConnectedSpace X ∧ FlatAt n p := by
  obtain ⟨d,hpos,hsize⟩ := h
  have hdim := K.real_dimension_of_atlas ha p
  exact K.theorem_1_6_paper ha hc hd hb (by omega) hpos hsize

/- Both second threshold conclusions use the same witness. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (h : ∃ d : ℕ, 1 ≤ d ∧ (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X := by
  obtain ⟨d,_,hsize⟩ := h
  exact ⟨K.theorem_1_8_paper ha hc hd hb hsize,K.theorem_1_9 ha hc hd hb hsize⟩

/- Only holomorphic sectional curvature enters this estimate. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : ∀ x (u : TangentSpace (𝓡 (m+1)) x), u ≠ 0 →
      0 ≤ D.sectionalCurvature x u (K.J x u)) (hpos : 1 ≤ d) (q : X) :
    Module.finrank ℂ (O n p d) ≤ (n+(d-1)).choose (d-1) +
      (Module.finrank ℂ (K.sectionalNullSpan n q) + d - 1).choose d :=
  K.dimension_le_sectionalNullSpan ha hc hd ((K.sectionalLowerBound_iff 0).mpr hs) hpos p q

/- The Hausdorff bound is on the entire proper limit at infinity. -/
example {Y : Type} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (h : AtInfinity p o)
    (hneg : ¬∃ y : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
      c * r^(2*n) ≤ (g.volumeMeasure (ball y r)).toReal) :
    dimH (Set.univ : Set Y) ≤ ((2*n-1:ℕ):ℝ≥0∞) :=
  K.dimension_at_infinity hdim hc hd hb h hneg

/- The regular point can be found in any given nonempty open set of
the chosen limit. The diagonal is on the original manifold. -/
example (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (hr : Tendsto R atTop atTop) (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (o : Y) (ν : Measure Y)
      (B : BlowDown X o), StrictMono φ ∧ B.scale = R ∘ φ ∧
      (∀ i, B.center i = p) ∧ AtInfinity p o ∧
      NormalizedLimit o g.volumeMeasure ν B.radii B.sample ∧
      dimH (Set.univ : Set Y) ≤ ((2*n-1:ℕ):ℝ≥0∞) ∧
      ∀ U : Set Y, IsOpen U → U.Nonempty →
        ∃ q ∈ U, ∃ j < 2*n, TangentAt q (0 : Flat j) ∧
          _root_.CheegerColding.IsRegularPoint.{0} j q ∧
          Nonempty (EuclideanDiagonal g.volumeMeasure (2*n) j B.radii B.sample q) := by
  obtain ⟨φ,Y,dY,hY,bY,hB,o,ν,B,hφ,_,hs,hp,hi,H,hD,hreg⟩ :=
    K.section_four_geometry hdim hc hd hb p R hR hr hneg
  exact ⟨φ,Y,dY,hY,bY,hB,o,ν,B,hφ,hs,hp,hi,H,hD,hreg⟩

/- The Euclidean comparison at nonintegral orders in Definition 1.4. -/
open GrowthApproximation in
example {a : ℝ} (ha : 0 ≤ a) (q : EuclideanSpace ℂ (Fin n)) :
    realGrowth (holAlgebra 𝓘(ℂ,EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) q a =
      euclideanSpaceO q ⌊a⌋₊ ∧
    Module.rank ℂ
      (realGrowth (holAlgebra 𝓘(ℂ,EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) q a) =
        ↑((n + ⌊a⌋₊).choose ⌊a⌋₊) :=
  ⟨euclidean_real_growth_eq q ha, (euclidean_real_rank q ha).2⟩

/- The cardinal estimate includes compact manifolds. -/
open GrowthApproximation in
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : ∀ x (u : TangentSpace (𝓡 (m+1)) x), u ≠ 0 →
      0 ≤ D.sectionalCurvature x u (K.J x u)) {a : ℝ} (ha' : 0 ≤ a) :
    FiniteDimensional ℂ (realGrowth (holomorphicAlgebra n) p a) ∧
    Module.rank ℂ (realGrowth (holomorphicAlgebra n) p a) ≤ ↑((n + ⌊a⌋₊).choose ⌊a⌋₊) :=
  K.growth_rank_real ha hc hd ((K.sectionalLowerBound_iff 0).mpr hs) p ha'

/- The thresholds can be stated entirely in cardinal ranks. -/
example (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional) :
    (∀ (q : X) (d : ℕ), FiniteDimensional ℂ (O n q d) ∧
      Module.rank ℂ (O n q d) ≤ ↑((n + d).choose d) ∧
      (1 ≤ d → (Module.rank ℂ (O n q d) = ↑((n + d).choose d) ↔ FlatAt n q))) ∧
    ((∃ (q : X) (d : ℕ), 1 ≤ d ∧
      ↑((n+d).choose d - (n+d-2).choose (d-1) + 1) ≤ Module.rank ℂ (O n q d)) →
      SimplyConnectedSpace X ∧ ∀ q : X, FlatAt n q) ∧
    ((∃ (q : X) (d : ℕ), 1 ≤ d ∧ ↑((n-1+d).choose d + 1) ≤ Module.rank ℂ (O n q d)) →
      MaximalVolumeGrowth g.volumeMeasure n ∧ BiholomorphicToSpace n X) :=
  K.rigidity_by_rank ha hc hd hb

/- The two greatest values are both attained. -/
example (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsGreatest (attainedDimensions n d) ((n+d).choose d) ∧
    IsGreatest (attainedDimensions n d \ {(n+d).choose d})
      ((n+d).choose d - (n+d-2).choose (d-1)) :=
  largest_and_second_largest hn hd

/- The first two values of the dimension for complex curves differ by
one at each positive order. -/
example (hd : 1 ≤ d) :
    IsGreatest (attainedDimensions 1 d) (d+1) ∧
    IsGreatest (attainedDimensions 1 d \ {d+1}) d := by
  have h := largest_and_second_largest (n:=1) le_rfl hd
  rw [N₂,N₁,show 1+d = d+1 by omega,
    show d+1-2 = d-1 by omega,Nat.choose_self,Nat.choose_succ_self_right] at h
  simpa only [Nat.add_sub_cancel] using h

/- The large-order claim, including real exponents and real dimension
zero. The cutoff is selected before the exponent and the center. -/
open GrowthApproximation in
example {l : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin l)) Y] [IsManifold (𝓡 l) ∞ Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
    {g : RiemannianMetric l Y} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional) :
    ∀ c : ℝ, 0 < c → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ q : Y,
      c * d^n ≤ (Module.finrank ℂ (realGrowth (holomorphicAlgebra n) q d) : ℝ) →
        MaximalVolumeGrowth g.volumeMeasure n :=
  (K.paper_main_results ha hc hd hb).2.1

/- Exact cutoff for the universal volume implication. -/
example (hn : 1 ≤ n) (c : ℝ) :
    ForcesMaximalVolume n d ⌈c * (d:ℝ)^n⌉₊ ↔
      ((n-1+d).choose d : ℝ) < c * (d:ℝ)^n :=
  liu_criterion_iff hn c

/- At n = d = 2 the product has dimension three. Equality does not
suffice. Raising the required dimension to four does suffice. -/
example : ¬ForcesMaximalVolume 2 2 3 ∧ ForcesMaximalVolume 2 2 4 := by
  rw [forcesMaximalVolume_iff (by decide), forcesMaximalVolume_iff (by decide)]
  decide

/- Changing centers preserves the filtration and the degree. -/
open GrowthApproximation in
example {Y : Type*} [MetricSpace Y] (A : Subalgebra ℂ (Y → ℂ)) (q r : Y)
    (f : Y → ℂ) {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    realGrowth A q a = realGrowth A r a ∧
    exponents q f = exponents r f ∧
    sInf (exponents q f) = sInf (exponents r f) ∧
    growthSpectrum A q d = growthSpectrum A r d :=
  ⟨realGrowth_center_eq A q r ha,exponents_center_eq q r f,
    degree_center_eq q r f,growthSpectrum_center_eq A q r d⟩

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.PaperSupplement

open Liu PaperMixed

/- The zero function, the point, and the case of no real variables. -/
example {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    (ha : K.AtlasCompatible n) (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    ∀ k, CovariantVanishing D p (fun _ => 0) k := by
  intro k
  apply (covariantVanishing_iff_le_orderAt K ha hd p 0 k).mpr
  rw [(orderAt_eq_top _ _).mpr rfl]
  exact le_top

example (p d : ℕ) :
    Module.finrank ℂ (mixedSpace p 0 d) = (p+d).choose d ∧
      Module.finrank ℂ (mixedSpace p 0 d) ≤ (d+1)^p := by
  exact ⟨full_space (.inl rfl),by simpa using remark_2_11_ii_all p 0 d⟩

example (d : ℕ) : Module.finrank ℂ (harmonicSpace 0 d) = 1 := by
  simp [remark_2_10_all]

example (p q : ℕ) : Module.finrank ℂ (mixedSpace p q 0) = 1 := by
  rw [full_space (.inr (by decide)),Nat.choose_zero_right]

example : (∃ φ, StrictMono φ ∧ Alternating.twoLimits φ) ∧ ¬ Alternating.twoLimits id :=
  Alternating.subsequence_matters

/- Direct use of Theorems 1.8 and 1.9 from the closed fundamental form. -/
example {m n : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
    (g : RiemannianMetric m X) (H : HermitianData g) (ha : H.Compatible n)
    (hc : H.Closed) (hcomplete : letI := g.toMetricSpace; CompleteSpace X)
    (hb : nonnegativeBisectional g H) :
    letI := g.toMetricSpace
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    (∃ (p : X) (d : ℕ), 1 ≤ d ∧ ↑((n-1+d).choose d + 1) ≤ Module.rank ℂ (O n p d)) →
      (∃ q : X, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
        c * r^(2*n) ≤ (g.volumeMeasure (g.ball q r)).toReal) ∧
      BiholomorphicToSpace n X :=
  (from_closed_main g H ha hc hcomplete hb).2.2

end KahlerRigidity.PaperSupplement
