import KahlerRigidity.CheegerColding.DimensionRigidity
import KahlerRigidity.CheegerColding.ProperCoordinates
import KahlerRigidity.CheegerColding.AffineHolomorphic
import KahlerRigidity.CheegerColding.RayCoordinates
import KahlerRigidity.CheegerColding.LinearGradient

/-!
# Unconditional uniformization at the linear growth threshold

The sharp slope comparison makes the real and imaginary parts affine
along every geodesic. One regular point is then enough to obtain
coordinates on the whole manifold. Both directions are holomorphic.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding


variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}


local notation "E" => (Fin n → ℂ)

/-- Global holomorphic coordinates with components in the original
linear growth space. -/
theorem linear_growth_coordinates
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n 1 + 1 ≤ Module.finrank ℂ (O n p 1)) :
    ∃ F : X → E, (∀ j, (fun y => F y j) ∈ O n p 1) ∧ Function.Bijective F ∧
      ∀ x, x ∈ HolomorphicImage.regular F := by
  let _ := noncompact_of_threshold hsize
  have hm : 0 < m := by omega
  have ht := (K.estimates ha hm hc hd hb).1
  obtain ⟨x,F,_,hf,hreg⟩ := full_source_rank ht
    (fun z => smooth_control hd z (ha z).1) hsize isOpen_univ ⟨p,Set.mem_univ p⟩
  refine ⟨F,hf,bijective_regular_of_rays ha hdim (differentiable_of_coordinates hf) x hreg ?_⟩
  exact K.holomorphic_affine_rays ha hc hb (fun j => (hf j).1)
    (fun j => K.linear_gradient_constant ha hm hc hd hb (hf j))

/-- Theorem 1.9 for d = 1 without any uniformization hypothesis. -/
theorem theorem_1_9_linear
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : n + 1 ≤ Module.finrank ℂ (O n p 1)) :
    BiholomorphicToSpace n X := by
  have hn : N₃ n 1 = n := by rw [N₃,Nat.choose_one_right]; omega
  have hs : N₃ n 1 + 1 ≤ Module.finrank ℂ (O n p 1) := by rwa [hn]
  obtain ⟨F,hf,hbij,hreg⟩ := K.linear_growth_coordinates ha hdim hc hd hb hs
  exact biholomorphic_of_bijective_regular (differentiable_of_coordinates hf) hbij hreg

end KahlerRigidity.Liu.ParallelComplexStructure
