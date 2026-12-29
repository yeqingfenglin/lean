import Applications.KahlerCompactness

/-!
# From measured compactness to Theorem 1.8

One Euclidean model works for every integer growth order. At each order
one subsequence works for a full family and all its products. In particular
the squares have the mean value property at order twice the original one.
The final count uses the real-coordinate Jacobian bound of the companion
library, without choosing complex coordinates on the collapsed limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

open MvPolynomial

namespace KahlerRigidity.CheegerColding

variable {j n d : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [ChartedSpace (Fin n → ℂ) X]
    {p : X} {B : BlowDown X (0 : Flat j)}

/-- A common family in the real coordinates of the measured limit.
The uniform estimate also controls points outside the sampled image. -/
structure HolomorphicLimitFamily (B : BlowDown X (0 : Flat j)) (n : ℕ)
    [ChartedSpace (Fin n → ℂ) X] (p : X) (d : ℕ) where
  index : ℕ → ℕ
  increasing : StrictMono index
  source : Fin (Module.finrank ℂ (O n p d)) → ℕ → X → ℂ
  polynomial : Fin (Module.finrank ℂ (O n p d)) → MvPolynomial (Fin j) ℂ
  independent : LinearIndependent ℂ polynomial
  original : ∀ a i, source a i ∈ O n p d
  degree : ∀ a, (polynomial a).totalDegree ≤ d
  normalized : ∀ a i y, dist (B.center (index i)) y ≤ B.scale (index i) → ‖source a i y‖ ≤ 1
  converges : ∀ a, TendstoLocallyUniformly (fun i z => source a i (B.sample (index i) z))
    (fun z => realEval z (polynomial a)) atTop
  on_balls : ∀ z : Flat j, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ a, ∀ y ∈ B.sourceBall (index i) z R,
      dist (source a i y) (realEval (B.coordinates (index i) y) (polynomial a)) < ε
  mean : ∀ a, BallMeanValue (fun z => realEval z (polynomial a))
  product_mean : ∀ a b, BallMeanValue (fun z => realEval z (polynomial a * polynomial b))

namespace HolomorphicLimitFamily

variable (F : HolomorphicLimitFamily B n p d)

/-- Every product is obtained by multiplying the original approximants,
with the same indices and samples. This includes the diagonal case. -/
theorem product_limit (a b : Fin (Module.finrank ℂ (O n p d))) :
    (∀ i, F.source a i * F.source b i ∈ O n p (2*d)) ∧
    TendstoLocallyUniformly
      (fun i z => (F.source a i * F.source b i) (B.sample (F.index i) z))
      (fun z => realEval z (F.polynomial a * F.polynomial b)) atTop := by
  refine ⟨fun i => growth_mul (F.original a i) (F.original b i),?_⟩
  simpa only [map_mul,Pi.mul_def] using
    (F.converges a).mul₀ (F.converges b) (F.mean a).1 (F.mean b).1

/-- The pairings are complex bilinear. No conjugation appears in this identity. -/
theorem gradient_pairing (a b : Fin (Module.finrank ℂ (O n p d))) :
    ∑ l, pderiv l (F.polynomial a) * pderiv l (F.polynomial b) = 0 := by
  refine orthogonal_of_ball_means (fun _ => rfl) (fun _ => rfl) (F.mean a) (F.mean b) ?_
  simpa only [map_mul,Pi.mul_def] using F.product_mean a b

include F in
theorem dimension :
    Module.finrank ℂ (O n p d) ≤ (j/2+d).choose d := by
  simpa only [Fintype.card_fin] using
    isotropic_family_bound F.independent F.degree F.gradient_pairing

end HolomorphicLimitFamily
end KahlerRigidity.CheegerColding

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

/-- Compactness of holomorphic functions on a measured Euclidean
blow-down, using the original inverse coordinates on the source. -/
theorem holomorphic_compactness [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (B : BlowDown X (0 : Flat j)) (p : X) (d : ℕ) :
    Nonempty (HolomorphicLimitFamily B n p d) := by
  have hm : 0 < m := by omega
  let M := K.ricciSource hc hd hb
  let _ : ProperSpace X := M.proper
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  have hw : B.WeakVolume g.volumeMeasure B.coordinates := weak_volume M B
  let W := B.measuredData (volume_ball_ne_top hc hd) hw
  obtain ⟨φ,hφ,f,P,hi,hf,hdeg,hlim,hmean,hpair,_,hn⟩ :=
    normalized_limit_polynomials B hg ht (K.mean_stable ha hm hdim hc hd hb B p (2*d))
  refine ⟨⟨φ,hφ,f,P,hi,hf,hdeg,hn,hlim,?_,hmean,hpair⟩⟩
  intro z R hR ε hε
  have hu := fun a => W.uniform_on_ball hg ht hφ (hf a) (hn a) (hlim a) z R hR ε hε
  filter_upwards [eventually_all.mpr hu] with i hi' a y hy
  exact (hi' a y hy).2

/-- The collapsed alternative before imposing any lower bound on
holomorphic dimension. The Euclidean model is chosen before the order. -/
theorem collapsed_holomorphic_limit [NoncompactSpace X]
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X)
    (hneg : ¬MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ j < 2*n, ∃ B : BlowDown X (0 : Flat j), Collapsing B g.volumeMeasure n ∧
      NormalizedLimit 0 g.volumeMeasure (unitVolume j) B.radii B.sample ∧
      B.WeakVolume g.volumeMeasure B.coordinates ∧
      ∀ d : ℕ, Nonempty (HolomorphicLimitFamily B n p d) := by
  obtain ⟨j,hj,B,hc',H,hw⟩ := K.collapsed_measured_limit hdim hc hd hb p hneg
  exact ⟨j,hj,B,hc',H,hw,K.holomorphic_compactness ha hdim hc hd hb B p⟩

/-- Theorem 1.8 via the two successive limits of Section 4. -/
theorem theorem_1_8_via_compactness
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ := noncompact_of_threshold hsize
  by_contra hneg
  obtain ⟨j,hj,B,_,_,_,hfamily⟩ := K.collapsed_holomorphic_limit ha hdim hc hd hb p hneg
  obtain ⟨F⟩ := hfamily d
  have hbound : Module.finrank ℂ (O n p d) ≤ (n-1+d).choose d :=
    F.dimension.trans (Nat.choose_le_choose d (by omega))
  exact Nat.not_succ_le_self _ (hsize.trans hbound)

end KahlerRigidity.Liu.ParallelComplexStructure
