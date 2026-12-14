import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Removing a complex coordinate

The projection and zero insertion depend only on the omitted coordinate.
Constancy along a complex line follows by restricting to a disc within
the neighborhood of vanishing directional derivative.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Filter Metric
open scoped Topology

private theorem omit_axis {k : ℕ} (j : Fin (k+1)) :
    ∃ (P : (Fin (k+1) → ℂ) →L[ℂ] (Fin k → ℂ))
      (I : (Fin k → ℂ) →L[ℂ] (Fin (k+1) → ℂ)),
      ∀ v, I (P v) + v j • (Pi.single j 1 : Fin (k+1) → ℂ) = v := by
  let P : (Fin (k+1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v i => v (j.succAbove i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let I : (Fin k → ℂ) →ₗ[ℂ] (Fin (k+1) → ℂ) :=
    { toFun := fun w => Fin.insertNth (α := fun _ => ℂ) j 0 w
      map_add' := by
        intro v w
        apply funext
        rw [Fin.forall_iff_succAbove j]
        simp
      map_smul' := by
        intro c w
        apply funext
        rw [Fin.forall_iff_succAbove j]
        simp }
  refine ⟨P.toContinuousLinearMap, I.toContinuousLinearMap, ?_⟩
  intro v
  change Fin.insertNth (α := fun _ => ℂ) j 0 (j.removeNth v) + v j • Pi.single j 1 = v
  rw [Fin.insertNth_removeNth]
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [hi]

/-- A vanishing coordinate derivative on a neighborhood permits one to
drop that coordinate for evaluations throughout a smaller neighborhood. -/
theorem drop_coordinate {n : ℕ} (j : Fin n) (a : Fin n → ℂ) :
    ∃ (P : (Fin n → ℂ) →L[ℂ] (Fin (n-1) → ℂ))
      (I : (Fin (n-1) → ℂ) →L[ℂ] (Fin n → ℂ)),
      ∀ f : (Fin n → ℂ) → ℂ,
        (∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z ∧ fderiv ℂ f z (Pi.single j 1) = 0) →
        ∀ᶠ z in 𝓝 a, f (a + I (P (z-a))) = f z := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ k =>
    obtain ⟨P, I, hPI⟩ := omit_axis j
    refine ⟨P, I, ?_⟩
    intro f hf
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hf
    let b := fun z => a + I (P (z-a))
    have hb : Tendsto b (𝓝 a) (𝓝 a) := by
      have hc : Continuous b := by unfold b; fun_prop
      simpa [b] using hc.tendsto a
    have hw : Tendsto (fun z => (z-a) j) (𝓝 a) (𝓝 0) := by
      have hc : Continuous (fun z => (z-a) j) := by fun_prop
      simpa using hc.tendsto a
    have he := half_pos hε
    filter_upwards [hb.eventually (ball_mem_nhds a he), hw.eventually (ball_mem_nhds 0 he)]
      with z hz hz'
    let u : Fin (k+1) → ℂ := Pi.single j 1
    let l := fun t : ℂ => b z + t • u
    have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) (ε/2)) : HasDerivAt (f ∘ l) 0 t := by
      have hl : dist (l t) a < ε := by
        have hdist : dist (l t) (b z) = ‖t‖ := by
          simp [dist_eq_norm, l, norm_smul, u, Pi.norm_single]
        refine (dist_triangle (l t) (b z) a).trans_lt ?_
        rw [hdist]
        rw [mem_ball, dist_zero_right] at ht
        exact (add_lt_add ht (mem_ball.mp hz)).trans_eq (add_halves ε)
      obtain ⟨h₁, h₂⟩ := h hl
      have hline : HasDerivAt l u t := by
        simpa only [l, one_smul] using (((hasDerivAt_id' t).smul_const u).const_add (b z))
      exact h₂ ▸ h₁.hasFDerivAt.comp_hasDerivAt t hline
    have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (ε/2)).isPreconnected
      (f := f ∘ l) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun _ ht => (hd _ ht).deriv) (mem_ball_self he) hz'
    have h0 : l 0 = b z := by simp [l]
    have h1 : l ((z-a) j) = z := by
      unfold l b u
      rw [add_assoc, hPI, add_comm a, sub_add_cancel]
    simpa only [Function.comp_apply, h0, h1] using heq

end KahlerRigidity.CheegerColding
