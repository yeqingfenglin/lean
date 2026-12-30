import KahlerRigidity.WeightedHolomorphic
import KahlerRigidity.FiniteFibers
import KahlerRigidity.FiniteFibersSurjective

/-!
# The finite holomorphic projection of the original manifold

Under the growth threshold the weighted interpolation argument applies to
every regular preimage. Hence the finite bound and the unramified covering
hold on the manifold itself. The polynomial equations cut out an ambient
algebraic set in which the joint evaluation is an open embedding on the
indicated dense open set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding HolomorphicImage
open scoped ENNReal

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


/-- Each regular point can be separated from all other points of its fiber. -/
theorem high_growth_interpolates
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) :
    ∀ x, x ∈ HolomorphicImage.regular B.f → B.Interpolates x :=
  fun _ hx => K.regular_sheet_interpolation ha hdim hc hd hb hsize B hx

theorem high_growth_finite_fibers
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ B : GrowthFieldGenerators n d p,
      (∀ z, (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).Finite ∧
        (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).ncard ≤ B.k) ∧
      (∀ᵐ z ∂volume, (B.f ⁻¹' {z}).Finite ∧ (B.f ⁻¹' {z}).ncard ≤ B.k) ∧
      IsOpen B.sheetLocus ∧ Dense B.sheetLocus ∧ Dense (B.f ⁻¹' B.sheetLocus) ∧
      B.f ⁻¹' B.sheetLocus ⊆ HolomorphicImage.regular B.f ∧
      IsCoveringMapOn B.f B.sheetLocus ∧ IsProperMap (B.sheetLocus.restrictPreimage B.f) ∧
      InjOn B.graphMap (B.f ⁻¹' B.sheetLocus) ∧
      ∃ e : (B.f ⁻¹' B.sheetLocus) ≃ₜ (B.projection ⁻¹' B.sheetLocus),
        ∀ x, e x = B.pointOnSheets x := by
  let _ := proper_of_complete hc hd
  obtain ⟨B⟩ := K.high_growth_field ha hdim hc hd hb hsize
  exact ⟨B,GrowthFieldGenerators.finite_fibers_of_interpolate_sheet (B := B)
    (K.high_growth_interpolates ha hdim hc hd hb hsize B)⟩

theorem high_growth_open_embedding
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (B : GrowthFieldGenerators n d p) (M : GrowthFieldGenerators.Equations B),
      B.equationsIdeal.IsPrime ∧ IsOpen M.good ∧ Dense M.good ∧
      Topology.IsOpenEmbedding M.affineMap ∧
      (∀ P, (∀ x ∈ M.good, MvPolynomial.eval (B.values x) P = 0) ↔ P ∈ B.equationsIdeal) := by
  obtain ⟨B⟩ := K.high_growth_field ha hdim hc hd hb hsize
  obtain ⟨M⟩ := B.equations_nonempty
  exact ⟨B,M,B.equationsIdeal_prime,M.good_open,M.good_dense,
    M.affineMap_embedding (K.high_growth_interpolates ha hdim hc hd hb hsize B),
    M.vanishing_on_good⟩

theorem high_growth_mass
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) (A : RegularAtlas B.f)
    (z : E) {r : ℝ} (hr : 0 < r) :
    A.logMass z r ≤ (B.k : ℝ≥0∞) * projectiveMass n := by
  have h := K.high_growth_interpolates ha hdim hc hd hb hsize B
  exact GrowthFieldGenerators.logMass_of_separation
    (GrowthFieldGenerators.separated_dense_of_interpolate_sheet (B := B) h) A z hr

end KahlerRigidity.Liu.ParallelComplexStructure
