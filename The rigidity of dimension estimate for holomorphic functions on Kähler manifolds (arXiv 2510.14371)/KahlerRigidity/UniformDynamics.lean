import KahlerRigidity.UniformDynamicsCriterion
import KahlerRigidity.HighGrowthCoordinates
import KahlerRigidity.HighGrowthSeparation

/-!
# Uniformization by a weighted holomorphic action

A semisimple action on polynomial-growth functions and a proper tuple
of positive eigenfunctions imply biholomorphic equivalence with affine
space. We use the jet and separation theorems at the dimension threshold.
The action is specified by tangent vectors at each point, without any
assumption on the completeness of a vector field or on the existence of
a flow.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open PoincareMT Set
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

open UniformDynamics

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- The final dynamical implication for Theorem 1.9. -/
theorem uniformization_of_control_eigenfunctions
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    (E : Set (X → ℂ)) (w : (X → ℂ) → ℝ)
    (hhol : ∀ f ∈ E, ∃ k, f ∈ O n p k)
    (hV : ∀ x, ∃ v : TangentSpace (𝓡 (m+1)) x, ∀ f ∈ E,
      mvfderiv (𝓡 (m+1)) f x v = (w f:ℂ)*f x)
    (hspan : ∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
      Submodule.span ℂ {fun x => g x - g p | g ∈ E})
    (hprop : ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ E) ∧
      (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x)) :
    BiholomorphicToSpace n X := by
  refine criterion K ha (by omega) hc hd (K.ricci_nonneg hb) p ?_ hV hprop
  refine coordinates_of_span (p:=p) (fun h => K.separates_of_control ha hdim hc hd hb hctrl h)
    (fun q => ?_) hhol hspan
  obtain ⟨e,F,hF,hhol',hr,_⟩ := K.coordinates_of_control ha hdim hc hd hb hctrl q
  exact ⟨e,F,hF,hhol',hr⟩

theorem uniformization_of_eigenfunctions
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (E : Set (X → ℂ)) (w : (X → ℂ) → ℝ)
    (hhol : ∀ f ∈ E, ∃ k, f ∈ O n p k)
    (hV : ∀ x, ∃ v : TangentSpace (𝓡 (m+1)) x, ∀ f ∈ E,
      mvfderiv (𝓡 (m+1)) f x v = (w f:ℂ)*f x)
    (hspan : ∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
      Submodule.span ℂ {fun x => g x - g p | g ∈ E})
    (hprop : ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ E) ∧
      (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x)) :
    BiholomorphicToSpace n X :=
  K.uniformization_of_control_eigenfunctions ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) E w hhol hV hspan hprop

end KahlerRigidity.Liu.ParallelComplexStructure
