import KahlerRigidity.UniformDynamicsBiholo
import KahlerRigidity.UniformDynamicsSpan
import KahlerRigidity.GrowthExponentFilter
import KahlerRigidity.ChengYauMetric

/-!
# Eigenfunctions spanning the polynomial-growth algebra

It suffices to have point separation and regular tuples in some
polynomial growth classes. There is no fixed degree bound on the
eigenfunctions used to represent a tuple.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.UniformDynamics

open CheegerColding CheegerColding.HolomorphicImage

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {E : Set (X → ℂ)} {w : (X → ℂ) → ℝ}

local notation "A" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Fin n → ℂ)
local notation "C" => 𝓘(ℂ,ℂ)

variable {p : X}

theorem coordinates_of_span
    (hsep : ∀ {x y : X}, x ≠ y → ∃ e : ℕ, ∃ f ∈ O n p e, f x = 1 ∧ f y = 0)
    (hreg : ∀ q : X, ∃ (e : ℕ) (F : X → A), (∀ i, (fun x => F x i) ∈ O n p e) ∧
      MDifferentiable J J F ∧ q ∈ regular F)
    (hhol : ∀ f ∈ E, ∃ k, f ∈ O n p k)
    (hspan : ∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈ Submodule.span ℂ (centered E p)) :
    Coordinates n E := by
  have hh (f : X → ℂ) (hf : f ∈ E) : MDifferentiable J C f :=
    (hhol f hf).choose_spec.1
  refine ⟨hh,?_,fun q => choose_regular hh q ?_⟩
  · intro x y he
    by_contra hn
    obtain ⟨k,f,hf,hx,hy⟩ := hsep hn
    have h := value_of_span he (hspan k f hf)
    exact one_ne_zero (hx.symm.trans (h.trans hy))
  · intro v hv
    obtain ⟨k,F,hF,hG,hr⟩ := hreg q
    have hi : (mfderiv J J F q).IsInvertible := hr
    apply hi.injective
    rw [map_zero]
    suffices mfderiv J J F q v = (0:A) from this
    funext i
    rw [←component hG]
    exact derivative_of_span hh hv (hF i).1 (hspan _ _ (hF i))

open PoincareMT Liu Liu.GrowthApproximation

variable {m : ℕ} [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

theorem criterion
    (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (p : X) (H : Coordinates n E)
    (hV : ∀ x, ∃ v : TangentSpace (𝓡 (m+1)) x, ∀ f ∈ E,
      mvfderiv (𝓡 (m+1)) f x v = (w f:ℂ)*f x)
    (hprop : ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ E) ∧
      (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x)) :
    BiholomorphicToSpace n X := by
  obtain ⟨r,F,hF,hpos,hpr⟩ := hprop
  have hs := local_action H (fun f hf => (K.smooth_and_linear ha (H.hol f hf)).1) hV
  have S : System n E w := ⟨H,hs,r,(fun i => ⟨F i,hF i⟩),hpos,hpr⟩
  apply S.uniformization _ p
  rintro f hf ⟨M,hM⟩ x y
  have he : f ∈ realGrowth (holomorphicAlgebra n) p 0 := by
    refine ⟨H.hol f hf,M,(norm_nonneg _).trans (hM p),fun z => ?_⟩
    rw [Real.rpow_zero,mul_one]
    exact hM z
  have hz := realGrowth_zero (K.uniformGradient ha hm hc hd hr) he
  exact (hz x).trans (hz y).symm

end KahlerRigidity.UniformDynamics
