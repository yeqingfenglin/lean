import KahlerRigidity.GrowthProjection

/-!
# Reconstruction on the unit ball

The same finite set of evaluations recovers every function in the
growth space at every point, including points far outside the unit ball.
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


theorem reconstruction (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) (p : X) (d : ℕ) :
    ∃ (k : ℕ) (z : Fin k → X) (F : X → Fin k → ℂ),
      (∀ j, dist p (z j) ≤ 1) ∧ (∀ j, (fun x => F x j) ∈ growthSpace A p d) ∧
      ∀ f ∈ growthSpace A p d, ∀ x, f x = ∑ j, f (z j) * F x j := by
  classical
  obtain ⟨s,hsub,hs,hi⟩ := exists_injective_evaluation hg ht hc p d
  let _ := hs.fintype
  obtain ⟨L,hL⟩ := (evaluationOn A p d s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let e := (Fintype.equivFin s).symm
  let G := fun j : s => L (Pi.single j (1 : ℂ))
  refine ⟨_,fun j => (e j).val,fun x j => (G (e j)).val x,
    fun j => ?_,fun j => (G (e j)).property,fun f hf x => ?_⟩
  · rw [dist_comm]
    exact hsub (e j).property
  · have hid : (⟨f,hf⟩ : growthSpace A p d) = ∑ j : s, f j.val • G j := by
      have heval : evaluationOn A p d s ⟨f,hf⟩ =
          ∑ j : s, f j.val • Pi.single j (1 : ℂ) := by
        funext i
        change f i.val = _
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        _ = L (evaluationOn A p d s ⟨f,hf⟩) := (DFunLike.congr_fun hL ⟨f,hf⟩).symm
        _ = _ := by rw [heval, map_sum]; simp [G]
    have ht := congrArg (fun g : growthSpace A p d => g.val x) hid
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at ht
    exact ht.trans (e.sum_comp (fun j => f j.val * (G j).val x)).symm

end KahlerRigidity.Liu.GrowthApproximation
