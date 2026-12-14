import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Stable coordinates for a finite-dimensional invariant space

The ambient space can be infinite-dimensional. Generalized eigenvectors
of the restriction are generalized eigenvectors of the ambient map.
When the zero block consists of constants, the image of the invariant
space gives a canonical complement to that block.
-/

noncomputable section
set_option autoImplicit false

open Module

namespace LiuUniformization

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {V : Submodule ℂ A}
  [FiniteDimensional ℂ V] {T : Module.End ℂ A}

/-- Select coordinates among the generalized eigenvectors of the ambient map. -/
theorem exists_adapted_basis (hV : ∀ x ∈ V, T x ∈ V)
    (hneg : ∀ μ : ℂ, Module.End.HasEigenvalue (T.restrict hV) μ → μ.re < 0) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (w : Fin (finrank ℂ V) → ℂ),
      ∀ i, (w i).re < 0 ∧ (b i).val ∈ T.maxGenEigenspace (w i) := by
  classical
  let L : Module.End ℂ V := T.restrict hV
  let S := {v : V | ∃ μ : ℂ, v ∈ L.maxGenEigenspace μ}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← L.iSup_maxGenEigenspace_eq_top]
    exact iSup_le fun μ _ hv => Submodule.subset_span (show _ ∈ S from ⟨μ, hv⟩)
  obtain ⟨s, hs, hspan, hlin⟩ := exists_linearIndependent ℂ S
  let b := Basis.mk hlin (by rw [Subtype.range_coe, hspan]; exact hS)
  let e := b.indexEquiv (Module.finBasis ℂ V)
  let B := b.reindex e
  have hB (i : Fin (finrank ℂ V)) : ∃ μ : ℂ, B i ∈ L.maxGenEigenspace μ := by
    change B i ∈ S
    simp only [B, Basis.reindex_apply, b, Basis.mk_apply]
    exact hs (e.symm i).property
  choose w hw using hB
  refine ⟨B, w, fun i => ⟨hneg _ ?_, ?_⟩⟩
  · have h : L.HasUnifEigenvalue (w i) ⊤ :=
      (Submodule.ne_bot_iff _).mpr ⟨B i, hw i, B.ne_zero i⟩
    exact h.lt zero_lt_one
  · have hi := hw i
    unfold L Module.End.maxGenEigenspace at hi
    rw [T.genEigenspace_restrict V ⊤ (w i) hV] at hi
    exact hi

/-- Split off the constant direction without diagonalizability. The hypothesis
on the zero block rules out a nilpotent chain ending in the constant vector. -/
theorem exists_stable_complement (hV : ∀ x ∈ V, T x ∈ V)
    (e : V) (he : T e = 0) (hzero : Module.End.maxGenEigenspace (T.restrict hV) 0 ≤ ℂ ∙ e)
    (hneg : ∀ μ : ℂ, Module.End.HasEigenvalue (T.restrict hV) μ → μ ≠ 0 → μ.re < 0) :
    ∃ (W : Submodule ℂ A) (hW : ∀ x ∈ W, T x ∈ W),
      W ≤ V ∧ V = W ⊔ ℂ ∙ (e : A) ∧ Disjoint W (ℂ ∙ (e : A)) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (T.restrict hW) μ → μ.re < 0) := by
  let W := V.map T
  have hWV : W ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hV x hx
  have hW : ∀ x ∈ W, T x ∈ W := fun x hx => ⟨x, hWV hx, rfl⟩
  have hker (x : A) (hx : x ∈ V) (h : T (T x) = 0) : x ∈ ℂ ∙ (e : A) := by
    have hx' : (⟨x, hx⟩ : V) ∈ Module.End.maxGenEigenspace (T.restrict hV) 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      rw [zero_smul, sub_zero, pow_two, Module.End.mul_apply]
      exact Subtype.ext h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hzero hx')
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have htriv (x : A) (hx : x ∈ W) (h : T x = 0) : x = 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker y hy h)
    rw [← hc, map_smul, he, smul_zero]
  let _ := Submodule.finiteDimensional_of_le hWV
  have hi : Function.Injective (T.restrict hW) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (htriv x x.property (congrArg Subtype.val hx))
  refine ⟨W, hW, hWV, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (sup_le hWV ((Submodule.span_singleton_le_iff_mem _ _).mpr e.property))
    intro x hx
    have hx' : T x ∈ W := ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨T x, hx'⟩
    have hy' : T y = T x := congrArg Subtype.val hy
    refine Submodule.mem_sup.mpr ⟨y, y.property, x - y, ?_, add_sub_cancel _ _⟩
    apply hker _ (V.sub_mem hx (hWV y.property))
    rw [map_sub, hy', sub_self, map_zero]
  · apply Submodule.disjoint_def.mpr
    intro x hx hxe
    apply htriv x hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxe
    rw [← hc, map_smul, he, smul_zero]
  · intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have htx : T x = μ • (x : A) := congrArg Subtype.val hx.apply_eq_smul
    have hne : (x : A) ≠ 0 := fun h => hx.2 (Subtype.ext h)
    refine hneg μ (Module.End.hasEigenvalue_of_hasEigenvector
      (x := (⟨x, hWV x.property⟩ : V)) ⟨Module.End.mem_eigenspace_iff.mpr
        (Subtype.ext htx), fun h => hne (congrArg Subtype.val h)⟩) ?_
    intro h
    rw [h, zero_smul] at htx
    exact hne (htriv x x.property htx)

end LiuUniformization
