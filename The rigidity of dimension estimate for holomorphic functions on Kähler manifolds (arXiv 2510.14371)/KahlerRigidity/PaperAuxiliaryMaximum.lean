import KahlerRigidity.PaperAuxiliaryBarrier

/-!
# Uniqueness for harmonic polynomial slices on the unit ball

Multiply a putative nonzero value by a complex scalar so that its
real part equals minus two. Adding the radial barrier forces a strictly
negative interior minimum and a strictly negative Laplacian there.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff

namespace KahlerRigidity

namespace PaperMixed
open InnerProductSpace CheegerColding.MixedLimit
open scoped Laplacian

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin q) ℝ

theorem lap_shift (P : Q) (c : ℂ) (hh : lap (realVariables p q) P = 0) :
    lap (realVariables p q) (C c * P + barrier p q) = -((q:ℕ)*2) := by
  rw [←lap_barrier]
  have he : lap (realVariables p q) (C c * P + barrier p q) =
      C c * lap (realVariables p q) P + lap (realVariables p q) (barrier p q) := by
    simp only [lap,map_add,pderiv_C_mul,Finset.mul_sum,Finset.sum_add_distrib]
  rw [he,hh,mul_zero,zero_add]

theorem slice_zero (hq : 0 < q) {P : Q} (hh : lap (realVariables p q) P = 0)
    (z : V) (hb : ∀ y : Y, ‖y‖ = 1 → mixedEval z y P = 0)
    (x : Y) (hx : ‖x‖ < 1) : mixedEval z x P = 0 := by
  by_contra hn
  let c : ℂ := -2 / mixedEval z x P
  let F := C c * P + barrier p q
  let f := fun y : Y => (mixedEval z y F).re
  have he (y : Y) : f y = (c * mixedEval z y P).re + (1 - ‖y‖^2) := by
    unfold f F
    rw [map_add,map_mul,eval_barrier,show mixedEval z y (C c) = c from aeval_C _ _,
      Complex.add_re,Complex.ofReal_re]
  have hneg : f x < 0 := by
    rw [he,show c * mixedEval z x P = -2 from div_mul_cancel₀ _ hn]
    norm_num
    nlinarith [sq_nonneg ‖x‖]
  have hcont : Continuous f := Complex.continuous_re.comp
    (continuousOn_univ.mp (analytic_slice F z).continuousOn)
  obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall (0:Y) 1).exists_isMinOn
    ⟨x,by simpa using hx.le⟩ hcont.continuousOn
  have hyneg : f y < 0 := (hmin (by simpa using hx.le : x ∈ closedBall (0:Y) 1)).trans_lt hneg
  have hy' : ‖y‖ < 1 := by
    have hy₁ : ‖y‖ ≤ 1 := by simpa using hy
    apply hy₁.lt_of_ne
    intro he'
    simp [he,hb _ he',he'] at hyneg
  have hm : IsLocalMin f y := hmin.isLocalMin
    (closedBall_mem_nhds_of_mem (by simpa using hy'))
  have hh' := lap_at_min F z y hm
  rw [lap_shift P c hh] at hh'
  rw [show (2:Q) = 1+1 by norm_num] at hh'
  simp at hh'
  have : 0 < (q:ℝ) := by exact_mod_cast hq
  linarith

theorem zero_of_mixed_zero {P : Q} (h : ∀ z : V, ∀ y : Y, mixedEval z y P = 0) :
    P = 0 := by
  apply eq_of_eval_real
  intro w hw
  let z : V := WithLp.toLp 2 (fun i => w (.inl i))
  let y : Y := WithLp.toLp 2 (fun i => (w (.inr i)).re)
  have he : coords z y = w := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Complex.ext rfl (hw (.inr i)).symm
  rw [map_zero,←he,←eval_coords]
  exact h z y

/-- The kernel of P ↦ Δₓ((1−|x|²)P) is zero. -/
theorem barrier_injective (hq : 0 < q) (P : Q)
    (hh : lap (realVariables p q) (barrier p q * P) = 0) : P = 0 := by
  apply zero_of_mixed_zero
  intro z
  have hb (y : Y) (hy : ‖y‖ = 1) : mixedEval z y (barrier p q * P) = 0 := by
    rw [map_mul,eval_barrier,hy]
    simp
  have he : (fun y : Y => mixedEval z y P) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0:Y) zero_lt_one] with x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    have hh' := slice_zero hq hh z hb x hx'
    rw [map_mul,eval_barrier] at hh'
    have hp : 0 < 1-‖x‖^2 := sub_pos.mpr (by nlinarith [norm_nonneg x])
    exact (mul_eq_zero.mp hh').resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')
  exact congrFun ((analytic_slice P z).eq_of_eventuallyEq analyticOnNhd_const he)

end PaperMixed

end KahlerRigidity
