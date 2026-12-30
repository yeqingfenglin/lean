import KahlerRigidity.RadialDescent
import KahlerRigidity.FlatExponentialCover

/-!
# Descent from a holomorphic exponential in arbitrary dimension

The radial estimate and the existence of minimizing initial vectors
allow descent of every linear growth function once the ambient
dimension is maximal at a positive integer order.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff ENNReal

namespace KahlerRigidity

open CheegerColding

variable {n m d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  {p : X}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

/-- Under equality at degree `d`, pullback along a holomorphic radial
parametrization recovers the full dimension at degree one. -/
theorem linear_dimension_of_radial_space {F : E → X}
    (h₀ : F 0 = p) (hF : MDifferentiable 𝓘(ℂ, E) Iₙ F)
    (hu : ∀ z, dist p (F z) ≤ ‖z‖)
    (hl : ∀ y, ∃ z, F z = y ∧ ‖z‖ = dist p y)
    (hpos : 1 ≤ d) (hsize : Module.finrank ℂ (O n p d) = N₁ n d) :
    Module.finrank ℂ (O n p 1) = n + 1 := by
  have hh (f) (hf : f ∈ holomorphicAlgebra n (X := X)) :
      f ∘ F ∈ holAlgebra 𝓘(ℂ, E) E :=
    (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) f from hf).comp hF
  have h := radial_descent F h₀ (by simpa using hu) (by simpa using hl) hh hpos
    (by rw [euclidean_dimension]; exact Nat.choose_pos (Nat.le_add_left _ _))
    (by rw [euclidean_dimension]; exact hsize.ge)
  exact (LinearEquiv.ofBijective _ h).finrank_eq.trans
    ((euclidean_dimension n 1).trans (by rw [N₁, Nat.choose_one_right]))

namespace Liu.ParallelComplexStructure

open private minimizing_parameter from KahlerRigidity.LinearIsometry

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

/-- A holomorphic complete exponential in an orthonormal frame gives
flatness under maximal dimension at any positive integral growth order. -/
theorem flat_of_holomorphic_exponential
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hpos : 1 ≤ d)
    (hsize : Module.finrank ℂ (O n p d) = N₁ n d)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m+1)))
    (hL : ∀ v w, g.inner p (L v) (L w) = inner ℝ v w)
    (h₀ : (g.globalExponential hc p ∘ L) 0 = p)
    (hF : MDifferentiable 𝓘(ℂ, E) Iₙ (g.globalExponential hc p ∘ L)) :
    FlatAt n p := by
  let F := g.globalExponential hc p ∘ L
  have hnorm (z : E) : g.tangentNorm p (L z) = ‖z‖ := by
    unfold tangentNorm
    rw [hL, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hu (z : E) : dist p (F z) ≤ ‖z‖ := by
    have h := g.edist_globalGeodesic_le_tangentNorm hc p (L z)
      (s := 0) (t := 1) (by simp) (by simp)
    rw [(g.globalGeodesic_spec hc p (L z)).2.1, hnorm] at h
    have he : g.edist p (F z) ≤ ENNReal.ofReal ‖z‖ := by
      simpa only [F, Function.comp_apply, globalExponential, zero_sub, abs_neg, abs_one,
        one_mul] using h
    rw [hd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have hl (y : X) : ∃ z, F z = y ∧ ‖z‖ = dist p y := by
    obtain ⟨v,he,hn⟩ := minimizing_parameter hc hd p y
    refine ⟨L.symm v, ?_, ?_⟩
    · simpa only [F, Function.comp_apply, L.apply_symm_apply] using he
    · rw [← hnorm, L.apply_symm_apply, hn]
  have he := linear_dimension_of_radial_space h₀ hF hu hl hpos hsize
  exact K.linear_growth_isometry ha hdim hc hd hb he.ge

end Liu.ParallelComplexStructure

end KahlerRigidity
