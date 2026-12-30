import KahlerRigidity.JacobianWeight
import KahlerRigidity.UniformWeightBridge

/-!
# A density for the construction of global logarithmic weights

The vanishing locus is excluded when taking the supremum of the logarithm
minus the distance penalty. Every point contributing to the supremum is
regular.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


open Jacobian

theorem high_growth_density
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (u : X → ℝ) (C : ℝ), Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∃ x, 0 < u x) ∧
      (∀ x, u x ≤ C * (1 + dist p x)^(4*n*(d-1)+2*d)) ∧
      (∀ x, 0 < u x → ContMDiffAt Iᵣ 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u y)) x) ∧
      (∀ x, 0 < u x → ∀ v, v ≠ 0 → 0 < K.planeTrace (fun y => Real.log (u y)) x v) := by
  obtain ⟨B⟩ := K.high_growth_field ha hdim hc hd hb hsize
  have ht : HolomorphicTuple K B.f := fun j => K.smooth_and_linear ha (B.coordinates j).1
  obtain ⟨C,_,hC⟩ := density_growth K (by omega) hc hd (K.ricci_nonneg hb) ht
    (fun j => (mem_growthSpace.mp (B.coordinates j)).2)
  refine ⟨density D B.f,C,(density_smooth K ht).continuous,density_nonneg _ _,?_,hC,
    log_density_smooth K ht,density_strict K ht hdim (K.ricci_nonneg hb)⟩
  have h := dense_nondegenerate K ht hdim (differentiable_of_coordinates B.coordinates) B.regular
  obtain ⟨x,_,hx⟩ := h.nonempty
  exact ⟨x,(density_pos D B.f x).mpr ((jacSq_pos_iff_rank K ht hdim x).mpr
    (interior_subset hx))⟩

end KahlerRigidity.Liu.ParallelComplexStructure
