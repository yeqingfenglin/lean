import KahlerRigidity.CheegerColding.WeightedGrowth
import KahlerRigidity.CheegerColding.PeakZero
import KahlerRigidity.CheegerColding.PeakContact

/-!
# Sampling holomorphic growth spaces at the inverse square-root scale

The degree is d t². The mesh is a fixed multiple of R / t, with no
dependence on the geometry of the ball or on its radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Real PoincareMT Metric
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {d : ℕ} {X : Type*} [MetricSpace X]

open KahlerRigidity.CheegerColding

private theorem sampling_parameters {R : ℝ} (hR : 0 < R) (d : ℕ) {t : ℕ} (ht : 0 < t) :
    ∃ a τ : ℝ, 0 < a ∧ 0 < τ ∧ a^2 = 16*τ ∧ 2 * ((d*t^2 : ℕ) : ℝ) ≤ τ * R^2 ∧
      a * (R / ((8 * ((d : ℝ) + 1) * exp 2) * (t : ℝ))) = exp (-2) := by
  let a := 8 * ((d : ℝ)+1) * t / R
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,a^2/16,ha,by positivity,by ring,?_,?_⟩
  · push_cast
    rw [show (a^2 / 16) * R^2 = (4 * ((d : ℝ)+1)^2) * (t:ℝ)^2 by
      unfold a
      field_simp
      ring]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d])
      (sq_nonneg _)
  · rw [exp_neg]
    unfold a
    field_simp

variable [ChartedSpace (Fin d → ℂ) X]

/-- Evaluation on a sufficiently fine net is injective. -/
theorem sampling_bound [ProperSpace X] {p : X}
    (ht : ThreeCircle p (holomorphicAlgebra d))
    (hg : UniformGradient (holomorphicAlgebra d (X := X)))
    (hcontact : ∀ (f : X → ℂ), f ∈ holomorphicAlgebra d →
      ∀ (q z : X) (a τ : ℝ), 0 < a → 0 < τ → a^2 = 16*τ →
      f z ≠ 0 → 0 < dist q z → a * dist q z < 1 →
      ¬ IsLocalMax (fun y => log (‖f y‖^2) + (-τ) * dist p y ^ 2 +
        a * dist q y - log (dist q y)) z)
    (l : ℕ) (R : ℝ) (hR : 0 < R) (t : ℕ) (ht' : 0 < t) (S : Finset X)
    (hnet : ∀ y ∈ closedBall p R, ∃ z ∈ S,
      dist y z ≤ R / ((8 * ((l : ℝ) + 1) * Real.exp 2) * (t : ℝ))) :
    Module.finrank ℂ (O d p (l*t^2)) ≤ S.card := by
  let V := O d p (l*t^2)
  let E : V →ₗ[ℂ] (↥S → ℂ) :=
    { toFun f j := f.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    change f.val = 0
    by_contra hne
    obtain ⟨a,τ,ha,hτ,he,hs,he'⟩ := sampling_parameters hR l ht'
    obtain ⟨x,hx,hfx,hmax⟩ := weighted_peak ht f.property hne hR hτ hs
    obtain ⟨q,hq,hqx⟩ := hnet x hx
    have hnear : a * dist q x ≤ exp (-2) := by
      rw [dist_comm]
      exact (mul_le_mul_of_nonneg_left hqx ha.le).trans_eq he'
    have hfc : Continuous f.val := MDifferentiable.continuous f.property.1
    have hm := fun z => hcontact f.val f.property.1 q z a τ ha hτ he
    exact no_zero_near_peak (hg.interior q) f.property.1 hfc ha hfx hmax hm hnear
      (congrFun hf ⟨q,hq⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hle

end KahlerRigidity.Liu.ParallelComplexStructure
