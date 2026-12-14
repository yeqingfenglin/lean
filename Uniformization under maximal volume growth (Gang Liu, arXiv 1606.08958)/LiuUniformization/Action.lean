import LiuUniformization.Spectral
import LiuUniformization.Affine
import Mathlib.RingTheory.Derivation.Basic

/-!
# From pointwise affine equations to the nonconstant matrix block

We use the basis of functions from (6.2), with the constant function
indexed by `none`. The pointwise identities determine both invariance
of its span and the matrix of the induced action modulo constants.
-/

noncomputable section
set_option autoImplicit false

open Module Set

namespace LiuUniformization

variable {X : Type*} {A : Subalgebra ℂ (X → ℂ)} {N : ℕ}
  {V : Submodule ℂ A} {b : Basis (Option (Fin N)) ℂ V}

/-- Deleting the constant basis function and adjoining constants recovers
the same space of functions. -/
theorem withConstants_basis (hb : (b none).val = 1) :
    withConstants (fun i => (b (some i)).val) = V := by
  have h := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top] at h
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)) ?_
  · rintro _ ⟨i, rfl⟩
    exact (b (some i)).property
  · rw [← hb]
    exact (b none).property
  · refine h.ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      change (b none).val ∈ _
      rw [hb]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    | some i => exact Submodule.mem_sup_left (Submodule.subset_span (mem_range_self i))

/-- The coefficient of function `j` in the derivative of function `i`
is the entry in row `j`, column `i` of the nonconstant block. -/
theorem block_of_action (hb : (b none).val = 1) (T : Derivation ℂ A A)
    {B : Matrix (Fin N) (Fin N) ℂ} {c : Fin N → ℂ}
    (heq : ∀ i x, (T (b (some i)).val).val x =
      c i + ∑ j, B j i * (b (some j)).val.val x) :
    ∃ hV : ∀ x ∈ V, T.toLinearMap x ∈ V,
      nonconstantBlock (U := ↥V) (T.toLinearMap.restrict hV) b = B := by
  let u (i : Fin N) : V := c i • b none + ∑ j, B j i • b (some j)
  have hu (i : Fin N) : T (b (some i)).val = (u i).val := by
    apply Subtype.ext
    funext x
    let ev : A →ₗ[ℂ] ℂ := (LinearMap.proj x).comp A.val.toLinearMap
    rw [heq]
    change _ = ev (V.subtype (u i))
    have he : ev (V.subtype (b none)) = 1 := by
      rw [Submodule.subtype_apply, hb]
      rfl
    simp only [u, map_add, map_smul, map_sum, he, smul_eq_mul, mul_one]
    rfl
  have hV : ∀ x ∈ V, T.toLinearMap x ∈ V := by
    change V ≤ V.comap T.toLinearMap
    refine (withConstants_basis hb).ge.trans (sup_le (Submodule.span_le.mpr ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
    · rintro _ ⟨i, rfl⟩
      change T (b (some i)).val ∈ V
      rw [hu]
      exact (u i).property
    · change T 1 ∈ V
      rw [T.map_one_eq_zero]
      exact V.zero_mem
  refine ⟨hV, ?_⟩
  ext j i
  rw [nonconstantBlock, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
  have hi : T.toLinearMap.restrict hV (b (some i)) = u i := Subtype.ext (hu i)
  rw [hi]
  change b.coord (some j) (u i) = B j i
  simp only [u, map_add, map_smul, map_sum]
  simp [Basis.coord_apply, Finsupp.single_apply]

end LiuUniformization
