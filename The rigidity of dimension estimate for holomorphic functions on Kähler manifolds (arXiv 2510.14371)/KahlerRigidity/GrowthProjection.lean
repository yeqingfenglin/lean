import KahlerRigidity.GrowthRatio
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A projection determined by finitely many evaluations

The topology on the space of all functions is the product topology.
The kernel of the projection is closed for pointwise convergence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}

theorem projection (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) (p : X) (d : ℕ) :
    ∃ P : (X → ℂ) →ₗ[ℂ] (X → ℂ), Continuous P ∧
      (∀ f, P f ∈ growthSpace A p d) ∧ ∀ f ∈ growthSpace A p d, P f = f := by
  obtain ⟨s,_,hs,hi⟩ := exists_injective_evaluation hg ht hc p d
  let _ := hs.fintype
  obtain ⟨L,hL⟩ := (evaluationOn A p d s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let E : (X → ℂ) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => f x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Continuous E := continuous_pi fun x => continuous_apply x.val
  let P := (growthSpace A p d).subtype.comp (L.comp E)
  refine ⟨P,continuous_subtype_val.comp (L.continuous_of_finiteDimensional.comp he),
    fun f => (L (E f)).property,fun f hf => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hL ⟨f,hf⟩)

end KahlerRigidity.Liu.GrowthApproximation
