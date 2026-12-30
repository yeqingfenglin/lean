import KahlerRigidity.Euclidean
import KahlerRigidity.Deck
import KahlerRigidity.Unitary
import KahlerRigidity.CheegerColding.MovingCenter

/-!
# The Euclidean assertions of Sections 2 and 3

Use the complex Euclidean norm and an arbitrary center. First identify
each function with a polynomial, then apply the dimension argument to
the resulting space of translation-invariant polynomials.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

variable {n d : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)

/-- The growth space with the Euclidean metric and its standard complex structure. -/
def euclideanSpaceO (p : E) (d : ℕ) :=
  growthSpace (holAlgebra 𝓘(ℂ,E) E) p d

/-- Theorem 2.7 with the Euclidean distance for the growth hypothesis. -/
theorem theorem_2_7 {p : E} {f : E → ℂ} (hf : f ∈ euclideanSpaceO p d) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ d ∧ ∀ z : E, eval z P = f z := by
  rw [euclideanSpaceO,CheegerColding.growthSpace_center_eq _ p 0] at hf
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  have hg : Differentiable ℂ f := mdifferentiable_iff_differentiable.mp hf.1
  obtain ⟨P,hP,he⟩ := polynomial_of_differentiable_growth (hg.comp e.differentiable)
    ((mem_growthSpace.mp hf).2.comp_lipschitz e.lipschitz (x:=0) (map_zero e))
  refine ⟨P,hP,fun z => ?_⟩
  exact (he (e.symm z)).trans (congrArg f (e.apply_symm_apply z))

theorem euclideanSpaceO_dimension (p : E) (d : ℕ) :
    Module.finrank ℂ (euclideanSpaceO p d) = (n+d).choose d := by
  rw [euclideanSpaceO,CheegerColding.growthSpace_center_eq _ p 0]
  exact euclidean_dimension n d

/-- Lemma 3.4. The affine deck bound specializes to the case A = 1.
The argument applies to every linear space of invariant functions and
does not require it to be the full space of invariants. -/
theorem lemma_3_4 {p c : E} (hd : 1 ≤ d) (V : Submodule ℂ (E → ℂ))
    (hV : V ≤ euclideanSpaceO p d)
    (hinv : ∀ f ∈ V, ∀ z, f (z+c) = f z)
    (hdim : Module.finrank ℂ (euclideanSpaceO p d) - (n+d-1).choose (d-1) + 1 ≤
      Module.finrank ℂ V) : c = 0 := by
  classical
  rw [euclideanSpaceO_dimension] at hdim
  choose P hp he using fun f : V => theorem_2_7 (hV f.property)
  let F : V →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
    { toFun := P
      map_add' := by
        intro a b
        apply MvPolynomial.funext
        intro z
        rw [map_add]
        exact (he (a+b) (WithLp.toLp 2 z)).trans
          (congrArg₂ (· + ·) (he a (WithLp.toLp 2 z)) (he b (WithLp.toLp 2 z))).symm
      map_smul' := by
        intro t a
        apply MvPolynomial.funext
        intro z
        rw [RingHom.id_apply,smul_eq_C_mul,map_mul,eval_C]
        exact (he (t • a) (WithLp.toLp 2 z)).trans
          (congrArg (t * ·) (he a (WithLp.toLp 2 z))).symm }
  have hinj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext x
    exact (he f x).symm.trans ((congrArg (eval x) h).trans (he g x))
  have hdeg : ∀ Q ∈ F.range, Q.totalDegree ≤ d := by
    rintro _ ⟨f,rfl⟩
    exact hp f
  by_contra hc
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  have hfree (z : Fin n → ℂ) : LinearMap.id (R:=ℂ) z + e c ≠ z := by
    intro h
    exact hc (e.injective ((add_left_cancel (h.trans (add_zero z).symm)).trans (map_zero e).symm))
  have hi : ∀ Q ∈ F.range, ∀ z, eval (LinearMap.id (R:=ℂ) z + e c) Q = eval z Q := by
    rintro _ ⟨f,rfl⟩ z
    exact (he f (e.symm z + c)).trans ((hinv _ f.property _).trans (he f (e.symm z)).symm)
  have h := affine_deck_bound hd F.range hdeg LinearMap.id (e c) hfree hi
  rw [LinearMap.finrank_range_of_inj hinj,Fintype.card_fin] at h
  omega

end KahlerRigidity
