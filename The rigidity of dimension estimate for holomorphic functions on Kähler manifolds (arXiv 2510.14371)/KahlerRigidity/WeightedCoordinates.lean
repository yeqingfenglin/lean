import KahlerRigidity.WeightedWeak
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.WeakDivergence

/-!
# The interior divergence equation for a localized harmonic function

The cutoff used to enter the energy completion changes the equation away
from the set on which it equals one. We use only coordinate tests supported
inside this smaller set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable [PreconnectedSpace X] {W : Set X}

/-- The scalar Laplace equation tested inside a prescribed set. -/
def WeakHarmonicOn (D : LeviCivitaData g) (W : Set X) (u : X → ℝ) : Prop :=
  ∀ a : X → ℝ, ContMDiff Iᵣ R ∞ a → HasCompactSupport a → tsupport a ⊆ W →
    (∫ x, u x * D.laplacian a x ∂g.volumeMeasure) = 0

/-- On the interior, the completed gradient pairing with any admissible
coordinate test vanishes. -/
theorem localized_divergence
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) X)
    (he : ContMDiffOn Iᵣ Iᵣ ∞ e e.source)
    (hei : ContMDiffOn Iᵣ Iᵣ ∞ e.symm e.target)
    {K O : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (hOW : e '' O ⊆ W) (hWΩ : W ⊆ Ω)
    (v : H1Zero D Ω) {u : X → ℝ} (hu : WeakHarmonicOn D W u)
    (hw : (toL2 D Ω v : X → ℝ) =ᵐ[g.volumeMeasure.restrict W] u)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    (∫ x in O, ∑ i, ∑ j, divergenceCoefficients g e x i j *
      localCoordinateDerivative e he hei hK hKs hOK (EuclideanSpace.single j 1) v x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) = 0 := by
  have hs' : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω :=
    fun x hx => ⟨hKs (hOK (hs hx)), hWΩ (hOW (mem_image_of_mem e (hs hx)))⟩
  let f := EnergyTest.ofCoordinates (D := D) e hei φ hφ hc hs'
  have hsW : tsupport (f : X → ℝ) ⊆ W :=
    (tsupport_coordinateExtension_subset_image e hc (hs'.trans inter_subset_left)).trans
      ((image_mono hs).trans hOW)
  rw [← divergence_integral_eq_local e he hei hK hKs hOK _ hs,
    gradientEnergy_eq_divergence_compact e he hei hK hKs v hφ hc hs' (hs.trans hOK),
    gradientEnergy_eq_neg_inner_laplacianLp, inner_laplacianLp_eq_integral, neg_eq_zero]
  refine Eq.trans ?_ (hu f f.smooth f.hasCompactSupport hsW)
  apply integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases h : x ∈ W
  · rw [hx h]
  · have hz : D.laplacian f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => h (hsW (D.tsupport_laplacian_subset f ht)))
    change _ * D.laplacian f x = _
    simp only [hz, mul_zero]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
