import LiuUniformization.Action
import LiuUniformization.Stable
import LiuUniformization.VectorField

/-!
# The affine contraction step of Liu's theorem

We work with the transpose of the matrix in (6.2), so each column is
the derivative of one coordinate. The affine part is unrestricted.
Only tangency to the embedded image is required, point by point.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Filter Module KahlerRigidity
open scoped Manifold Topology

namespace LiuUniformization

variable {N n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
  {V : Submodule ℂ (holomorphicAlgebra n (X := X))}

local notation "Iₙ" => 𝓘(ℂ, Space n)
local notation "Iᴺ" => 𝓘(ℂ, Space N)

def affineField (B : Matrix (Fin N) (Fin N) ℂ) (c : Space N) (z : Space N) : Space N :=
  fun i => c i + ∑ j, B j i * z j

theorem holomorphic_affineField (B : Matrix (Fin N) (Fin N) ℂ) (c : Space N) :
    MDifferentiable Iᴺ Iᴺ (affineField B c) := by
  apply Differentiable.mdifferentiable
  apply differentiable_pi.mpr
  intro i
  unfold affineField
  fun_prop

/-- The nonconstant members of a basis adapted to the constant function. -/
def coordinates (b : Basis (Option (Fin N)) ℂ V) : Fin N → holomorphicAlgebra n (X := X) :=
  fun i => (b (some i)).val

/-- Pointwise infinitesimal equation in the embedded manifold. -/
def TangentAction (b : Basis (Option (Fin N)) ℂ V)
    (B : Matrix (Fin N) (Fin N) ℂ) (c : Space N) : Prop :=
  ∀ x, ∃ v : TangentSpace Iₙ x, mfderiv Iₙ Iᴺ (values (coordinates b)) x v =
    affineField B c (values (coordinates b) x)

/-- Starting from a single stable affine field, derive the conclusion
of Theorem 1.1 including the growth bound on the chosen coordinates. -/
theorem chart_of_tangent_action
    (hg : ∀ u ∈ V, u.val ∈ O n p d)
    {b : Basis (Option (Fin N)) ℂ V} (hb : (b none).val = 1)
    (hf : AffineEmbedding n (coordinates b))
    {B : Matrix (Fin N) (Fin N) ℂ} {c : Space N}
    (ht : TangentAction b B c) (hrows : strictlyStableRows B) :
    PolynomialChart n p d := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis b
  have hh : MDifferentiable Iₙ Iᴺ (values (coordinates b)) :=
    holomorphic_family (p := p) (d := d) fun i => hg _ (b (some i)).property
  obtain ⟨T,hT⟩ := exists_derivation_of_tangent (F := coordinates b) hf.immersion
    ((holomorphic_affineField B c).comp hh) ht
  obtain ⟨hv,hblock⟩ := block_of_action (b := b) hb T (B := B) (c := c) hT
  have hte : T.toLinearMap (b none).val = 0 := by rw [hb]; exact T.map_one_eq_zero
  have hspec := spectral_of_rows (A := ↥(holomorphicAlgebra n (X := X))) (V := V) (T := T.toLinearMap) hv (b none) hte b rfl
    (by rw [hblock]; exact hrows)
  exact chart_of_derivation hf (withConstants_basis hb) hg T hv (b none) hb hspec.1 hspec.2

/-- Entrywise convergence of the nonconstant blocks suffices. The
embedding is tested only once, independently of the moving bases.
Neither the bases nor the affine terms need to converge. -/
theorem chart_of_limit_action {m : ℕ}
    {f : Fin m → holomorphicAlgebra n (X := X)} (hf : AffineEmbedding n f)
    (hspan : withConstants f = V) (hg : ∀ u ∈ V, u.val ∈ O n p d)
    (b : ℕ → Basis (Option (Fin N)) ℂ V) (hb : ∀ k, (b k none).val = 1)
    (B : ℕ → Matrix (Fin N) (Fin N) ℂ) (c : ℕ → Space N)
    (ht : ∀ k, TangentAction (b k) (B k) (c k))
    {w : Space N} (hw : ∀ i, (w i).re < 0)
    (hlim : ∀ i j, Tendsto (fun k => B k i j) atTop (𝓝 (if i = j then w i else 0))) :
    PolynomialChart n p d := by
  obtain ⟨k,hk⟩ := (eventually_strictlyStableRows (B := B) hw hlim).exists
  have hh : MDifferentiable Iₙ Iᴺ (values (coordinates (b k))) :=
    holomorphic_family (p := p) (d := d) fun i => hg _ (b k (some i)).property
  exact chart_of_tangent_action hg (hb k)
    (hf.change hh (hspan.trans (withConstants_basis (hb k)).symm)) (ht k) hk

end LiuUniformization

