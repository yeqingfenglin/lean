import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hilbert space transposition

A bound between two linear operators on a common test space produces
a norm-controlled solution of the transposed equation.
-/

set_option autoImplicit false
noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace

namespace PDEWeak.RoughPoisson.Energy

/-- Factor through the range of the first operator, extend the functional
without increasing its norm, and represent it by a Hilbert space vector. -/
theorem transpose {T H : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P Q : T →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖Q t‖ ≤ C * ‖P t‖)
    (w : H) :
    ∃ v : H, ‖v‖ ≤ C * ‖w‖ ∧ ∀ t, ⟪v, P t⟫ = ⟪w, Q t⟫ := by
  obtain ⟨g, hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hr (x : P.range) : P (g x) = x := by
    have hx : P.rangeRestrict (g x) = x := DFunLike.congr_fun hg x
    exact congrArg Subtype.val hx
  have hq (t : T) : Q (g (P.rangeRestrict t)) = Q t := by
    have hh := h (g (P.rangeRestrict t) - t)
    rw [map_sub, map_sub, hr, show (P.rangeRestrict t : H) = P t from rfl, sub_self,
      norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  let f : P.range →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap.comp (Q.comp g)
  have hf (x : P.range) : ‖f x‖ ≤ (C * ‖w‖) * ‖x‖ := by
    change ‖⟪w, Q (g x)⟫‖ ≤ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖w‖ * ‖Q (g x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (C * ‖P (g x)‖) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
      _ = _ := by rw [hr, Submodule.norm_coe, mul_left_comm, mul_assoc]
  let F := f.mkContinuous (C * ‖w‖) hf
  obtain ⟨G, hG, hGnorm⟩ := exists_extension_norm_eq P.range F
  refine ⟨(toDual ℝ H).symm G, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hGnorm]
    exact F.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) hf
  · intro t
    rw [toDual_symm_apply]
    exact (hG (P.rangeRestrict t)).trans (congrArg (fun x => ⟪w, x⟫) (hq t))

end PDEWeak.RoughPoisson.Energy
