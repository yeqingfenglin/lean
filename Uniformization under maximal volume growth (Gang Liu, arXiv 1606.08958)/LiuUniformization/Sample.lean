import LiuUniformization.Contraction
import LiuUniformization.Tangency

/-!
# A finite test for the global infinitesimal action

The points are chosen before the bases and operators. In particular, the
sample is fixed while the radius in a blow-down argument tends to infinity.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Module Filter KahlerRigidity
open scoped Manifold Topology

namespace LiuUniformization

variable {n N m d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
  {V : Submodule ℂ (holomorphicAlgebra n (X := X))}
  {f : Fin m → holomorphicAlgebra n (X := X)}
local notation "Iₙ" => 𝓘(ℂ, Space n)

def AgreesAt (L : Module.End ℂ V) (x : X) : Prop :=
  ∃ v : TangentSpace Iₙ x, ∀ u : V, mfderiv Iₙ 𝓘(ℂ, ℂ) u.val.val x v = (L u).val.val x

/-- Once tangency holds on the test set, the endomorphism extends to
a derivation of the entire algebra of holomorphic functions. -/
theorem derivation_of_agreement
    (hf : AffineEmbedding n f) (hs : withConstants f = V)
    (hg : ∀ u ∈ V, u.val ∈ O n p d) (L : Module.End ℂ V)
    (ht : ∀ x, AgreesAt L x) :
    ∃ T : Derivation ℂ (holomorphicAlgebra n (X := X)) (holomorphicAlgebra n (X := X)),
      ∀ u : V, T u.val = (L u).val := by
  have hm (i) : f i ∈ V := by
    rw [← hs]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  let g := fun i => (L ⟨f i,hm i⟩).val
  have hh : MDifferentiable Iₙ 𝓘(ℂ, Space m) (values f) :=
    holomorphic_family (p := p) (d := d) fun i => hg _ (hm i)
  have hh' : MDifferentiable Iₙ 𝓘(ℂ, Space m) (values g) :=
    holomorphic_family (p := p) (d := d) fun i => hg _ (L ⟨f i,hm i⟩).property
  unfold AgreesAt at ht
  choose ξ hξ using ht
  have hy (x : X) : mfderiv Iₙ 𝓘(ℂ, Space m) (values f) x (ξ x) = values g x := by
    funext i
    let P : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hcomp := mfderiv_comp_apply x (P.differentiable.mdifferentiable (values f x))
      (hh x) (ξ x)
    rw [mfderiv_eq_fderiv, P.hasFDerivAt.fderiv] at hcomp
    exact hcomp.symm.trans (hξ x ⟨f i,hm i⟩)
  exact ⟨derivationOfField ξ (holomorphic_field_action hh hf.immersion hh' ξ hy),
    fun u => Subtype.ext (funext fun x => hξ x u)⟩

/-- The test set has at most the dimension of the endomorphism space.
A single operator with stable block, checked on this set, suffices. -/
theorem finite_uniformization_test [FiniteDimensional ℂ V]
    (hf : AffineEmbedding n f) (hs : withConstants f = V)
    (hg : ∀ u ∈ V, u.val ∈ O n p d) :
    ∃ s : Finset X, s.card ≤ (finrank ℂ V)^2 ∧
      ∀ (N : ℕ) (b : Basis (Option (Fin N)) ℂ V), (b none).val = 1 →
      ∀ L : Module.End ℂ V, (∀ x ∈ s, AgreesAt L x) →
      strictlyStableRows (nonconstantBlock (U := ↥V) L b) → PolynomialChart n p d := by
  obtain ⟨s,hcard,h⟩ := finite_tangency_space_bound V
  refine ⟨s,hcard,fun N b hb L hL hstable => ?_⟩
  obtain ⟨T,hT⟩ := derivation_of_agreement hf hs hg L (h L hL)
  have hV : ∀ u ∈ V, T.toLinearMap u ∈ V := by
    intro u hu
    change T (⟨u,hu⟩ : V).val ∈ V
    rw [hT]
    exact (L ⟨u,hu⟩).property
  have hr : T.toLinearMap.restrict hV = L := LinearMap.ext fun u => Subtype.ext (hT u)
  have hte : T.toLinearMap (b none).val = 0 := by rw [hb]; exact T.map_one_eq_zero
  have hspec := spectral_of_rows (A := ↥(holomorphicAlgebra n (X := X))) (V := V) (T := T.toLinearMap) hV (b none) hte b rfl
    (by rw [hr]; exact hstable)
  exact chart_of_derivation hf hs hg T hV (b none) hb hspec.1 hspec.2

end LiuUniformization

