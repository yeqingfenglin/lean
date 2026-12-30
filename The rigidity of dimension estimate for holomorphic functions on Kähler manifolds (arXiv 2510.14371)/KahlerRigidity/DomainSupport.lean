import KahlerRigidity.DomainShift
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# Localizing weights to the support of a test
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


theorem weight_extension [SecondCountableTopology X] {S : Set X} (hΩ : IsOpen Ω) (hφ : ContMDiffOn Iᵣ R ∞ φ Ω)
    (hc : IsCompact S) (hs : S ⊆ Ω) :
    ∃ Φ : X → ℝ, ContMDiff Iᵣ R ∞ Φ ∧ HasCompactSupport Φ ∧
      ∀ x ∈ S, Φ =ᶠ[𝓝 x] φ := by
  obtain ⟨χ,hχ,cχ,sχ,_,h1,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) hc hΩ hs
  refine ⟨χ * φ,fun x => ?_,cχ.mul_right,fun x hx => ?_⟩
  · by_cases h : x ∈ tsupport χ
    · exact (hχ x).mul (hφ.contMDiffAt (hΩ.mem_nhds (sχ h)))
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy)]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

theorem energy_local {x : X} (he : φ =ᶠ[𝓝 x] θ) (v : TangentSpace Iᵣ x) :
    planeEnergy K φ x v = planeEnergy K θ x v := by
  simp only [planeEnergy,Poincare.mvfderiv_eq_of_eventuallyEq he]

theorem support_dbar_test (a b : EnergyTest D Ω) :
    tsupport (dbar K a b) ⊆ Ω :=
  (support_dbar_subset K ((isClosed_tsupport _).union (isClosed_tsupport _))
    (subset_union_left (s := tsupport (a : X → ℝ)))
    (subset_union_right (t := tsupport (b : X → ℝ)))).trans
    (union_subset a.support_subset b.support_subset)

theorem twisted_test_congr (a b : EnergyTest D Ω) {φ' θ' : X → ℝ}
    (he : ∀ x ∈ tsupport (dbar K a b), φ =ᶠ[𝓝 x] φ')
    (he' : ∀ x ∈ tsupport (dbar K a b), θ =ᶠ[𝓝 x] θ') :
    (fun x => halfWeight φ x • weightedLaplacian K θ a b x) =
    (fun x => halfWeight φ' x • weightedLaplacian K θ' a b x) := by
  rw [weightedLaplacian_congr K a.smooth b.smooth he']
  funext x
  by_cases hx : x ∈ tsupport (dbar K a b)
  · rw [halfWeight,halfWeight,(he x hx).self_of_nhds]
  simp [weightedLaplacian_eq_zero_off K _ a.smooth b.smooth hx]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
