import KahlerRigidity.FiniteCoordinatesSard

/-!
# Finite coordinates at the threshold of Theorem 1.9

The joint evaluation space of all polynomial-growth functions and the
closed value set of a fixed finite tuple both give finite coverings over
a dense open subset of complex affine space. The second projection is
finite and proper off one polynomial divisor.

The original manifold maps to the evaluation space. No separation of
points by polynomial-growth functions is assumed. The last statement
identifies the remaining obstruction to finiteness of regular fibers on
the manifold itself.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

variable (B : GrowthFieldGenerators n d p)

open MeasureTheory MvPolynomial

private theorem proper_restrict {Y : Type*} [TopologicalSpace Y]
    {F : Y → E} (hf : Continuous F) {V : Set E} (ho : IsOpen V)
    (hc : ∀ K : Set E, IsCompact K → K ⊆ V → IsCompact (F ⁻¹' K)) :
    IsProperMap (V.restrictPreimage F) := by
  have := ho.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.restrictPreimage,fun {K} hk => ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_val_preimage_restrictPreimage]
  exact hc _ (hk.image continuous_subtype_val) (image_subset_iff.mpr fun z _ => z.2)

omit [IsManifold Iₙ 1 X] in
theorem evaluation_proper : IsProperMap (B.sheetLocus.restrictPreimage B.evaluate) :=
  proper_restrict B.evaluate_continuous B.sheetLocus_open (fun _ => B.evaluation_compact)

omit [IsManifold Iₙ 1 X] in
theorem projection_proper :
    IsProperMap ({z | eval z B.divisor ≠ 0}.restrictPreimage B.projection) :=
  proper_restrict B.projection_continuous
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
    (fun _ hk hs => B.proper_off_divisor hk fun _ h => hs h)

/-- A regular fiber is finite exactly when its polynomial-growth
classes are all bounded. The bound may depend on the class. -/
theorem regular_finite_iff [ProperSpace X] {z : E}
    (hr : B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f) :
    (B.f ⁻¹' {z}).Finite ↔
    ∀ x, B.f x = z → ∃ R : ℝ, ∀ y, SameValues n p x y → dist y p ≤ R := by
  constructor
  · intro hf x hx
    obtain ⟨R,hR⟩ := (hf.image (fun y => dist y p)).bddAbove
    refine ⟨R,fun y hy => hR ⟨y,?_,rfl⟩⟩
    exact (show B.f x = B.f y from funext fun i => hy _ _ (B.coordinates i)).symm.trans hx
  · intro hb
    by_contra hn
    obtain ⟨x,hx,h⟩ := B.unbounded_class hr hn
    obtain ⟨R,hR⟩ := hb x hx
    obtain ⟨y,hy,he⟩ := h R
    exact hy.not_ge (hR y he)

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding MeasureTheory MvPolynomial

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- The geometric hypotheses give a single global choice of n
coordinates of growth at most d, regular almost everywhere in the
target, together with at most d^n extra generators. All covering and
properness conclusions concern the indicated evaluation spaces. -/
theorem high_growth_finite_coordinates
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ B : GrowthFieldGenerators n d p,
      IsOpen B.sheetLocus ∧ Dense B.sheetLocus ∧ Dense (B.f ⁻¹' B.sheetLocus) ∧
      IsCoveringMapOn B.evaluate B.sheetLocus ∧
      IsProperMap (B.sheetLocus.restrictPreimage B.evaluate) ∧
      IsCoveringMapOn B.projection B.sheetLocus ∧
      B.divisor ≠ 0 ∧ IsProperMap ({z | eval z B.divisor ≠ 0}.restrictPreimage B.projection) ∧
      (∀ z, eval z B.divisor ≠ 0 →
        (B.projection ⁻¹' {z}).Finite ∧ (B.projection ⁻¹' {z}).ncard ≤ B.k) ∧
      (∀ z, B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f →
        (B.evaluate ⁻¹' {z}).Finite ∧ (B.evaluate ⁻¹' {z}).ncard ≤ B.k) ∧
      (∀ᵐ z ∂volume, B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f ∧
        (B.f ⁻¹' {z}).Countable ∧ (∀ S : Set X, IsCompact S → (S ∩ B.f ⁻¹' {z}).Finite) ∧
        (B.evaluate ⁻¹' {z}).Finite ∧ (B.evaluate ⁻¹' {z}).ncard ≤ B.k) ∧
      (∀ z, B.f ⁻¹' {z} ⊆ HolomorphicImage.regular B.f →
        ((B.f ⁻¹' {z}).Finite ↔ ∀ x, B.f x = z → ∃ R : ℝ, ∀ y,
          GrowthFieldGenerators.SameValues n p x y → dist y p ≤ R)) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨B⟩ := K.high_growth_field ha hdim hc hd hb hsize
  exact ⟨B,B.sheetLocus_open,B.sheetLocus_dense,B.sheetLocus_preimage_dense,
    B.evaluation_covering,B.evaluation_proper,B.covering_hull,B.divisor_ne,
    B.projection_proper,fun _ => B.finite_fiber,fun _ => B.regular_evaluation_bound,
    B.fibers_ae,fun _ => B.regular_finite_iff⟩

end KahlerRigidity.Liu.ParallelComplexStructure
