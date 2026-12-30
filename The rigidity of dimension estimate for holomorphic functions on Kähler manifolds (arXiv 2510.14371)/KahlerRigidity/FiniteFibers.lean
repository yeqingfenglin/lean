import KahlerRigidity.FiniteFibersCovering
import KahlerRigidity.FiniteFibersMongeAmpere

/-!
# Actual fibers and an embedding on the open covering locus

The only interpolation hypothesis used here is pointwise on the regular
locus, in exactly the growth order obtained by the weighted construction.
The map of the original manifold over the open set of sheets is proper,
and the joint tuple identifies it homeomorphically with the corresponding
part of the closed value set.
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

open MeasureTheory HolomorphicImage
open scoped ENNReal

/-- The fixed finite tuple as a map onto the open part of its closed
joint value set. -/
def pointOnSheets (x : B.f ⁻¹' B.sheetLocus) : B.projection ⁻¹' B.sheetLocus :=
  ⟨B.point x,x.2⟩

omit [IsManifold Iₙ 1 X] in
theorem pointOnSheets_continuous : Continuous B.pointOnSheets :=
  (B.point_continuous.comp continuous_subtype_val).subtype_mk _

omit [IsManifold Iₙ 1 X] in
theorem pointOnSheets_surjective : Function.Surjective B.pointOnSheets := by
  intro a
  obtain ⟨x,_,hx⟩ := B.hull_realized a.val a.2
  have hz := congrArg B.projection hx
  exact ⟨⟨x,show B.projection (B.point x) ∈ B.sheetLocus from hz ▸ (show B.projection a.val ∈ B.sheetLocus from a.2)⟩,Subtype.ext hx.symm⟩

variable {B}

theorem pointOnSheets_proper (h : Dense B.separated) : IsProperMap B.pointOnSheets :=
  isProperMap_of_comp_of_t2 B.pointOnSheets_continuous
    (B.projection_continuous.restrictPreimage (s := B.sheetLocus)) (actual_proper h)

/-- The coordinate tuple is an embedding on the inverse image of the
open covering locus, and its image there is relatively closed. -/
def sheetHomeomorph (h : Dense B.separated) :
    (B.f ⁻¹' B.sheetLocus) ≃ₜ (B.projection ⁻¹' B.sheetLocus) :=
  let hi : Function.Injective B.pointOnSheets := fun _ _ he =>
    Subtype.ext (actual_injective h (Subtype.property _) (Subtype.property _)
      (congrArg (fun a : B.projection ⁻¹' B.sheetLocus => a.val.val) he))
  (Equiv.ofBijective _ ⟨hi,B.pointOnSheets_surjective⟩).toHomeomorphOfContinuousClosed
    B.pointOnSheets_continuous (pointOnSheets_proper h).isClosedMap

omit [IsManifold Iₙ 1 X] in
theorem separated_dense_of_interpolate_sheet
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → ∃ f ∈ O n p (d*(n+2)-n), f x = 1 ∧
      ∀ y, B.f y = B.f x → y ≠ x → f y = 0) : Dense B.separated :=
  dense_univ.mono (fun _ _ => B.separated_of_interpolation fun x _ hx => h x hx)

/-- This input is precisely the pointwise conclusion of
`UniformWeight.interpolate_sheet`. No additional separation, properness,
or regularity hypotheses are required. -/
theorem finite_fibers_of_interpolate_sheet [SecondCountableTopology X]
    (h : ∀ x, x ∈ HolomorphicImage.regular B.f → ∃ f ∈ O n p (d*(n+2)-n), f x = 1 ∧
      ∀ y, B.f y = B.f x → y ≠ x → f y = 0) :
    (∀ z, (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).Finite ∧
      (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).ncard ≤ B.k) ∧
    (∀ᵐ z ∂volume, (B.f ⁻¹' {z}).Finite ∧ (B.f ⁻¹' {z}).ncard ≤ B.k) ∧
    IsOpen B.sheetLocus ∧ Dense B.sheetLocus ∧ Dense (B.f ⁻¹' B.sheetLocus) ∧
    B.f ⁻¹' B.sheetLocus ⊆ HolomorphicImage.regular B.f ∧
    IsCoveringMapOn B.f B.sheetLocus ∧ IsProperMap (B.sheetLocus.restrictPreimage B.f) ∧
    InjOn B.graphMap (B.f ⁻¹' B.sheetLocus) ∧
    ∃ e : (B.f ⁻¹' B.sheetLocus) ≃ₜ (B.projection ⁻¹' B.sheetLocus),
      ∀ x, e x = B.pointOnSheets x := by
  have hs := separated_dense_of_interpolate_sheet (B := B) h
  exact ⟨actual_regular_bound hs,actual_finite_ae hs,B.sheetLocus_open,B.sheetLocus_dense,
    B.sheetLocus_preimage_dense,regular_over_sheetLocus hs,actual_covering hs,actual_proper hs,
    actual_injective hs,sheetHomeomorph hs,fun _ => rfl⟩

/-- The interpolation argument also bounds the Monge–Ampère mass for
all centers and scales. -/
theorem logMass_of_separation (h : Dense B.separated) (A : RegularAtlas B.f)
    (z : E) {r : ℝ} (hr : 0 < r) :
    A.logMass z r ≤ (B.k : ℝ≥0∞) * projectiveMass n := by
  rw [A.logMass_formula (differentiable_of_coordinates B.coordinates) z hr,
    ← kernel_total z hr,← lintegral_const_mul _ (kernel_measurable z hr)]
  apply lintegral_mono
  intro y
  apply mul_le_mul_left
  have he := encard_le_coe_iff_finite_ncard_le.mpr (actual_regular_bound h y)
  simpa only [HolomorphicImage.multiplicity,ENat.toENNReal_coe] using ENat.toENNReal_mono he

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
