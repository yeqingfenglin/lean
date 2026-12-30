import KahlerRigidity.GrowthExponent
import KahlerRigidity.UniformDerivationFiltration

/-!
# Euler fields on the growth filtration

For each ball and every degree up to a prescribed bound, the same
holomorphic field acts approximately by the degree. On a finite
truncation the Leibniz equations are imposed whenever both factors and
their product lie in the truncation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

/-- Simultaneous approximation of the Euler action on large balls. -/
def LocalEuler (m n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X]
    [ChartedSpace (Fin n → ℂ) X] (p : X) : Prop :=
  ∀ (d : ℕ) (S : GrowthSplitting (holomorphicAlgebra n) p d) (ε : ℝ), 0 < ε →
    ∀ᶠ R : ℝ in atTop, ∃ L : Module.End ℂ (X → ℂ),
      (∀ f ∈ O n p d, L f ∈ holomorphicAlgebra n) ∧
      (∀ x, ∃ v : TangentSpace (𝓡 (m+1)) x, ∀ f ∈ O n p d,
        L f x = mvfderiv (𝓡 (m+1)) f x v) ∧
      (∀ α ∈ S.degrees, ∀ f ∈ S.space α, ∀ x ∈ ball p R,
        ‖L f x - (α:ℂ)*f x‖ ≤ ε * maxModulus p f R)

/-- Filtration by real order up to and including degree d. -/
def filtered (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    Submodule ℂ (Module.End ℂ (X → ℂ)) where
  carrier := {L | ∀ α : ℝ, 0 ≤ α → α ≤ d → ∀ f ∈ realGrowth A p α,
    L f ∈ realGrowth A p α}
  zero_mem' _ _ _ _ _ := Submodule.zero_mem _
  add_mem' h k α ha hb f hf := Submodule.add_mem _ (h α ha hb f hf) (k α ha hb f hf)
  smul_mem' c _ h α ha hb f hf := Submodule.smul_mem _ c (h α ha hb f hf)

/-- The product rule through order d. -/
def Rule (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) (L : Module.End ℂ (X → ℂ)) : Prop :=
  ∀ f ∈ growthSpace A p d, ∀ h ∈ growthSpace A p d,
    f*h ∈ growthSpace A p d → L (f*h) = L f * h + f * L h

def Good (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) (L : Module.End ℂ (X → ℂ)) : Prop :=
  L ∈ filtered A p d ∧ Rule A p d L

/-- Positive spectrum modulo constants. -/
def Positive (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) (L : Module.End ℂ (X → ℂ)) : Prop :=
  ∀ (μ : ℂ) (f : X → ℂ), f ∈ growthSpace A p d → (∃ a b, f a ≠ f b) →
    (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re

end KahlerRigidity.UniformEuler
