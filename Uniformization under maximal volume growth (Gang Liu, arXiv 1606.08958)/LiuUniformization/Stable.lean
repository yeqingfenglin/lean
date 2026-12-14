import LiuUniformization.AdaptedBasis
import LiuUniformization.Affine
import LiuUniformization.Weights

/-!
# Extracting a global chart from a contracting derivation

We split off constants and take a generalized eigenbasis, without
assuming the action is diagonalizable. The Leibniz rule makes the
vanishing ideal homogeneous for the weights of the semisimple part.
The resulting diagonal maps extend the local coordinates globally.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module KahlerRigidity Topology
open scoped Manifold

namespace LiuUniformization

variable {n N d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
  {A : Subalgebra ℂ (X → ℂ)} {f : Fin N → A} {V : Submodule ℂ A}

/-- An affine embedding by a finite, invariant space with contracting
action modulo constants yields a polynomial-growth global chart.
The degree bound is unchanged. -/
theorem chart_of_derivation [FiniteDimensional ℂ V] (hf : AffineEmbedding n f)
    (hspan : withConstants f = V) (hg : ∀ u ∈ V, u.val ∈ O n p d)
    (T : Derivation ℂ A A) (hV : ∀ u ∈ V, T.toLinearMap u ∈ V)
    (e : V) (he : e.val = 1)
    (hzero : Module.End.maxGenEigenspace (M := ↥V) (T.toLinearMap.restrict hV : Module.End ℂ V) (0 : ℂ) ≤ ℂ ∙ e)
    (hneg : ∀ μ : ℂ, Module.End.HasEigenvalue (M := ↥V) (T.toLinearMap.restrict hV : Module.End ℂ V) μ →
      μ ≠ 0 → μ.re < 0) : PolynomialChart n p d := by
  have hte : T.toLinearMap e = 0 := by rw [he]; exact T.map_one_eq_zero
  obtain ⟨W,hW,hWV,hs,_,hstable⟩ :=
    exists_stable_complement (A := ↥A) (V := V) (T := T.toLinearMap) hV e hte hzero hneg
  let _ := Submodule.finiteDimensional_of_le hWV
  obtain ⟨b,w,hw⟩ := exists_adapted_basis (A := ↥A) (V := W) (T := T.toLinearMap) hW hstable
  let F := fun i => (b i).val
  have hF : ∀ j, (fun y => values F y j) ∈ O n p d :=
    fun j => hg _ (hWV (b j).property)
  have hsp : withConstants f = withConstants F := by
    rw [hspan, hs, he]
    exact congrArg (· ⊔ ℂ ∙ (1 : A)) (basis_span b).symm
  have ha := hf.change (holomorphic_family hF) hsp
  refine chart_of_diagonal_invariance hF ⟨ha.embedding,ha.algebraic.closed⟩ ha.immersion
    (a := fun i => Complex.exp (w i)) (fun _ => Complex.exp_ne_zero _) ?_ ?_
  · intro i
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr (hw i).1
  · exact derivation_invariance T (F := F) (w := w) (fun i => (hw i).2) ha.algebraic

end LiuUniformization

