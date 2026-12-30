import KahlerRigidity.PaperAuxiliaryDiagonal
import KahlerRigidity.PaperAuxiliaryUnitary
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The translation argument in Theorem 3.3

Choose an eigenbasis of the linear isometry. A translation removes all
components outside its fixed subspace. After the coefficient comparison
of Step 2, Lemma 3.4 applies to the surviving translation on the space
of invariant functions. Hence the affine map has a fixed point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

namespace PaperDeck

open scoped InnerProductSpace

variable {n d : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)

/-- A unitary transformation is semisimple by taking orthogonal complements
of invariant subspaces. -/
theorem unitary_semisimple (U : E ≃ₗᵢ[ℂ] E) :
    Module.End.IsSemisimple U.toLinearEquiv.toLinearMap := by
  let A := U.toLinearEquiv.toLinearMap
  apply Module.End.isSemisimple_iff.mpr
  intro W hW
  refine ⟨Wᗮ,?_,W.isCompl_orthogonal⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hW ⊢
  have hsurj : Function.Surjective (A.restrict hW) := by
    apply LinearMap.surjective_of_injective
    intro x y he
    exact Subtype.ext (U.injective (congrArg Subtype.val he))
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro x hx
  obtain ⟨y,hy⟩ := hsurj ⟨x,hx⟩
  have he : U y = x := congrArg Subtype.val hy
  rw [← he]
  exact (U.inner_map_map _ _).trans (hv y y.property)

/-- A system of complex linear coordinates that diagonalizes the unitary part. -/
theorem unitary_coordinates (U : E ≃ₗᵢ[ℂ] E) :
    ∃ (e : (Fin n → ℂ) ≃L[ℂ] E) (l : Fin n → ℂ), ∀ z, U (e z) = e (l*z) := by
  classical
  let S := {x : E | ∃ l : ℂ, U x = l • x}
  have htop : ⊤ ≤ Submodule.span ℂ S := by
    rw [← (unitary_semisimple U).iSup_eigenspace_eq_top]
    refine iSup_le fun l x hx => Submodule.subset_span ?_
    exact ⟨l,Module.End.mem_eigenspace_iff.mp hx⟩
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℂ S
  let : Finite s := hi.finite
  let := Fintype.ofFinite s
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → E)) := by
    rw [Subtype.range_val,he]
    exact htop
  let B := Module.Basis.mk hi hsp
  have hn : Fintype.card s = n := by
    rw [← Module.finrank_eq_card_basis B,finrank_euclideanSpace_fin]
  let j := Fintype.equivFinOfCardEq hn
  let C := B.reindex j
  have hel (i : Fin n) : C i ∈ S := by
    rw [show C i = (j.symm i).val by simp [C,B]]
    exact hs (j.symm i).property
  choose l hl using show ∀ i : Fin n, ∃ l : ℂ, U (C i) = l • C i from hel
  refine ⟨C.equivFun.symm.toContinuousLinearEquiv,l,fun z => ?_⟩
  change U (C.equivFun.symm z) = C.equivFun.symm (l*z)
  rw [C.equivFun_symm_apply,C.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hl,Pi.mul_apply,smul_smul,mul_comm]

/-- The translation decomposes into a removable part and a fixed vector. -/
theorem split_translation (l c : Fin n → ℂ) :
    ∃ a b : Fin n → ℂ, l*a + c = a + b ∧ l*b = b := by
  classical
  let a (i : Fin n) := c i / (1 - l i)
  let b (i : Fin n) := if l i = 1 then c i else 0
  refine ⟨a,b,?_,?_⟩
  · ext i
    by_cases he : l i = 1
    · simp [a,b,he]
    have hn : 1 - l i ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    simp only [a,b,Pi.add_apply,Pi.mul_apply,if_neg he,add_zero]
    field_simp
    ring
  · ext i
    by_cases he : l i = 1 <;> simp [b,he]

/-- Step 1. Translate the origin so that only the fixed part remains. -/
theorem shifted_invariant {f : E → ℂ} {U : E ≃ₗᵢ[ℂ] E} {a b c : E}
    (ha : U a + c = a+b) (hi : ∀ z, f (U z + c) = f z) :
    ∀ z, f (U z + b + a) = f (z + a) := by
  intro z
  rw [← hi (z+a),map_add,add_assoc,add_assoc,ha,add_comm b]

def shift (a : E) : (E → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun f z := f (z+a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_injective (a : E) : Function.Injective (shift a) := by
  intro f g he
  funext z
  simpa [shift] using congrFun he (z-a)

theorem shift_mem {f : E → ℂ} {p : E} (hf : f ∈ euclideanSpaceO p d) (a : E) :
    shift a f ∈ euclideanSpaceO 0 d := by
  rw [euclideanSpaceO,CheegerColding.growthSpace_center_eq _ p a] at hf
  have hg : Differentiable ℂ f := mdifferentiable_iff_differentiable.mp hf.1
  have hi : Isometry (fun z : E => z + a) := Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)
  exact ⟨mdifferentiable_iff_differentiable.mpr
    (hg.comp (differentiable_id.add (differentiable_const a))),
    (mem_growthSpace.mp hf).2.comp_lipschitz hi.lipschitz (zero_add a)⟩

theorem translation_invariant {U : E ≃ₗᵢ[ℂ] E} {b : E} (hb : U b = b)
    {f : E → ℂ} (hf : f ∈ euclideanSpaceO 0 d) (hi : ∀ z, f (U z+b) = f z) :
    ∀ z, f (z+b) = f z := by
  obtain ⟨e,l,hl⟩ := unitary_coordinates U
  have hb' : l * e.symm b = e.symm b := by
    apply e.injective
    rw [← hl,e.apply_symm_apply,hb]
  have hi' : ∀ z, (f ∘ e) (l*z+e.symm b) = (f ∘ e) z := by
    intro z
    rw [Function.comp_apply,map_add,← hl,e.apply_symm_apply,hi]
    rfl
  have hd : Differentiable ℂ f := mdifferentiable_iff_differentiable.mp hf.1
  have hg : HasGrowth 0 d (f ∘ e) :=
    (mem_growthSpace.mp hf).2.comp_lipschitz e.lipschitz (map_zero e)
  intro z
  simpa using diagonal_translation hb' hi' (hd.comp e.differentiable) hg (e.symm z) 1

/-- Step 3. The shift is an injective linear change of the invariant space.
The threshold in Lemma 3.4 therefore rules out any fixed translation part. -/
theorem translation_component_zero {p a b c : E} {U : E ≃ₗᵢ[ℂ] E}
    (ha : U a + c = a + b) (hb : U b = b)
    (hd : 1 ≤ d) (V : Submodule ℂ (E → ℂ)) (hV : V ≤ euclideanSpaceO p d)
    (hinv : ∀ f ∈ V, ∀ z, f (U z+c) = f z)
    (hdim : Module.finrank ℂ (euclideanSpaceO p d) - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ V) : b = 0 := by
  let W := V.map (shift a)
  have hW : W ≤ euclideanSpaceO 0 d := by
    rintro _ ⟨f,hf,rfl⟩
    exact shift_mem (hV hf) a
  apply lemma_3_4 hd W hW
  · rintro _ ⟨f,hf,rfl⟩
    exact translation_invariant hb (shift_mem (hV hf) a)
      (shifted_invariant ha (hinv _ hf))
  have he : Module.finrank ℂ V = Module.finrank ℂ W :=
    (V.equivMapOfInjective (shift a) (shift_injective a)).finrank_eq
  rw [he,euclideanSpaceO_dimension] at hdim
  rw [euclideanSpaceO_dimension]
  exact hdim

/-- All three steps of the deck transformation argument, for any invariant
space of the required dimension. -/
theorem isometry_fixed_point {p : E} (τ : E ≃ᵢ E) (hτ : Differentiable ℂ τ)
    (hd : 1 ≤ d) (V : Submodule ℂ (E → ℂ)) (hV : V ≤ euclideanSpaceO p d)
    (hinv : ∀ f ∈ V, ∀ z, f (τ z) = f z)
    (hdim : Module.finrank ℂ (euclideanSpaceO p d) - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ V) : ∃ z, τ z = z := by
  obtain ⟨U,_,hU⟩ := unitary_affine τ hτ
  obtain ⟨e,l,hl⟩ := unitary_coordinates U
  obtain ⟨a,b,ha,hb⟩ := split_translation l (e.symm (τ 0))
  have ha' : U (e a) + τ 0 = e a + e b := by
    rw [hl,← map_add e a b,← ha,map_add,e.apply_symm_apply]
  have hb' : U (e b) = e b := by rw [hl,hb]
  have hzero := translation_component_zero ha' hb' hd V hV
    (fun f hf z => (congrArg f (hU z).symm).trans (hinv f hf z)) hdim
  exact ⟨e a,by rw [hU,ha',hzero,add_zero]⟩

end PaperDeck

end KahlerRigidity
