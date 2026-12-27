import PDEWeak.LLZLocalizationCutoff
import PDEWeak.LLZReference
import PDEWeak.LLZBarrier
import PDEWeak.LLZTrace

/-!
# Localization to a smooth constant-density solution

Starting with the prepared comparison function on the closed unit ball,
we replace it near the boundary and solve a second Dirichlet problem.
The polynomial loss from the global Dirichlet estimate is removed by the
interior trace estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Metric Set InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open scoped ComplexOrder ContDiff
noncomputable section
namespace PDEWeak
variable {n : ℕ} {m : ℝ}
local notation "X" => ComplexModel n

namespace Localization

private theorem polynomial_loss {A C D r β : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hD : 0 < D) (hr : 0 < r) (hr1 : r ≤ 1) (hβ1 : β < 1) (n N : ℕ) :
    C*(9*(A*(D*r^(-10:ℝ))^n)/((D*r^β)^n/2))^N ≤
      (C*(18*A)^N)*r^(-((11*n*N : ℕ):ℝ)) := by
  have h : 9*(A*(D*r^(-10:ℝ))^n)/((D*r^β)^n/2) =
      (18*A)*r^(((-10:ℝ)-β)*n) := by
    rw [Real.rpow_mul_natCast hr.le, Real.rpow_sub hr, div_pow, mul_pow, mul_pow]
    field_simp
    ring
  rw [h,mul_pow,← mul_assoc,← Real.rpow_mul_natCast hr.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_ge hr hr1
  push_cast
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hβ1.le (Nat.cast_nonneg (α := ℝ) n)) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [h']

private theorem tolerance {D r β : ℝ} (hD : 0 < D) (hβ : 0 < β) (hr : 0 < r)
    (hr' : r ≤ D⁻¹ ^ β⁻¹) (n : ℕ) : (D*r^β)^n/2 ≤ 1 := by
  have h := Real.rpow_le_rpow hr.le hr' hβ.le
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hD.le) hβ.ne'] at h
  have he : D*r^β ≤ 1 := (mul_le_mul_of_nonneg_left h hD.le).trans_eq
    (mul_inv_cancel₀ hD.ne')
  linarith only [pow_le_one₀ (by positivity : 0 ≤ D*r^β) he (n := n)]

end Localization

open PDEWeak.Localization

theorem llz_localization (hn : 2 ≤ n) (hm : 0 < m) (M : ℝ) {D β σ : ℝ}
    (hD : 1 ≤ D) (hβ : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hsmall : 3*(n:ℝ)*σ ≤ β/2) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∀ u f : X → ℝ, BTSolution (interiorBall 0) u f → ContinuousOn u (ball 0 2) →
      (∀ x ∈ ball 0 1, UpperSemicontinuousAt f x) → m ≤ f 0 → f 0 ≤ M →
      ((∀ x ∈ ball 0 1, f x < ((f 0)^(n:ℝ)⁻¹ + D*r^β)^n) ∧
        ∃ v : X → ℝ, (∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 v x) ∧
          (∀ x ∈ closedBall 0 1, (complexHessian v x).PosDef) ∧
          (∀ x ∈ closedBall 0 1, f 0 ≤ (complexHessian v x).det.re) ∧
          (∀ x ∈ closedBall 0 1, |v x-u x| ≤ D*r^β) ∧
          (∀ x ∈ closedBall 0 1, (complexHessian v x).trace.re ≤ D*r^(-3*σ)) ∧
          (∀ x ∈ closedBall 0 1,
            |v x| + ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ D*r^(-10:ℝ)) ∧
          ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
            ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ D*r^(-10:ℝ)*dist y x) →
      ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧
        (∀ x ∈ ball 0 (1/4), (complexHessian v x).PosDef ∧ (complexHessian v x).det.re = f 0) ∧
        (∀ x ∈ closedBall 0 (1/16), |u x-v x| ≤ C*r^β) ∧
        ∀ x ∈ closedBall 0 (1/8), (complexHessian v x).trace.re ≤ C*r^(-3*(n:ℝ)^3*σ) ∧
          ((complexHessian v x)⁻¹).trace.re ≤ C*r^(-3*(n:ℝ)^3*σ) := by
  obtain ⟨A,_hA,hR⟩ := llz_reference_quantitative n
  obtain ⟨C,hC,N,hS⟩ := solve_cutoff hn hm
  let A' := max 1 A
  have hA' : 1 ≤ A' := le_max_left _ _
  let E := max (18*D) (C*(18*A')^N)
  have hE : 18*D ≤ E := le_max_left _ _
  have hED : D ≤ E := by linarith only [hE,hD]
  obtain ⟨L,ρ,hL,hρ,hρ',hT⟩ := llz_trace hn hm M (hD.trans hED) hβ (11*n*N) hσ hsmall
  have hD' := one_pos.trans_le hD
  refine ⟨max (17*D) L,min ρ (D⁻¹ ^ β⁻¹),hL.trans (le_max_right _ _),by positivity,
    (min_le_left _ _).trans hρ',?_⟩
  intro r hr hr' u f hs hu hf hb hb' hprep
  obtain ⟨hsrc,w,hw,hwp,hwd,hwu,hwt,hsz,hl⟩ := hprep
  have hrρ := hr'.trans (min_le_left _ _)
  have hr1 := hrρ.trans hρ'
  have he : 0 < D*r^β := by positivity
  let B := D*r^(-10:ℝ)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le hD
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num))
  have hpos := hm.trans_le hb
  obtain ⟨z,c,hz,hzp,hzd,hzw,hzc,hzs,hzl⟩ := hR w B (f 0) hB hpos hw hwp hwd hsz hl
  have hK := one_le_mul_of_one_le_of_one_le hA' (one_le_pow₀ hB (n := n))
  have hk : A*B^n ≤ A'*B^n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hB) n)
  have hδ := tolerance hD' hβ hr (hr'.trans (min_le_right _ _)) n
  obtain ⟨v,hv,hvz,hvp,hcore,hout,hall,hpoly⟩ :=
    hS _ (f 0) _ c hK hb (by positivity) hδ z hzd hzc
      (fun x hx => (hzs x hx).trans hk)
      (fun x hx y hy => (hzl x hx y hy).trans (mul_le_mul_of_nonneg_right hk dist_nonneg))
  have hnear (x : X) (hx : x ∈ closedBall (0:X) (3/4)) : |z x-u x| ≤ D*r^β := by
    rw [hzw hx]
    exact hwu x (closedBall_subset_closedBall (by norm_num) hx)
  have hv2 : ContDiff ℝ 2 v := hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have herr := LLZ.local_comparison (by omega : 0 < n) he hs hu hf hpos hsrc hz
    (fun x hx => hzp x (ball_subset_closedBall hx)) hnear (fun _ _ => hv2.contDiffAt)
    hvp (fun x hx => (hall x hx).1) hvz hout (fun x hx => (hall x hx).2)
  have hsub : ball (0:X) (1/4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hsub' := hsub.trans ball_subset_closedBall
  have hconst (x : X) (hx : x ∈ ball (0:X) (1/4)) :=
    And.intro (hvp x (hsub hx)) (hcore x hx)
  have h₂ (x : X) (hx : x ∈ ball (0:X) (1/4)) :
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ E*r^(-((11*n*N:ℕ):ℝ)) := by
    exact (hpoly x (hsub hx)).trans ((polynomial_loss (one_pos.trans_le hA') hC hD' hr hr1
      hβ1 n N).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hcomp (x : X) (hx : x ∈ ball (0:X) (1/4)) : |v x-w x| ≤ E*r^β := by
    have hxu := herr x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
    have hxw := hwu x (hsub' hx)
    rw [abs_sub_comm (w x)] at hxw
    refine (abs_sub_le _ (u x) _).trans ((add_le_add hxu hxw).trans ?_)
    rw [show 17*(D*r^β) + D*r^β = (18*D)*r^β by ring]
    exact mul_le_mul_of_nonneg_right hE (by positivity)
  have htr := hT r (f 0) hr hrρ hb hb' v w hv hconst h₂
    (fun x hx => (hw x (hsub' hx)).contDiffWithinAt)
    (fun x hx => ⟨hwp x (hsub' hx),hwd x (hsub' hx),(hwt x (hsub' hx)).trans
      (mul_le_mul_of_nonneg_right hED (by positivity))⟩) hcomp
  refine ⟨v,hv,hconst,?_,?_⟩
  · intro x hx
    rw [abs_sub_comm]
    refine (herr x (closedBall_subset_closedBall (by norm_num) hx)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro x hx
  have hle := mul_le_mul_of_nonneg_right (le_max_right (17*D) L)
    (by positivity : 0 ≤ r^(-3*(n:ℝ)^3*σ))
  exact ⟨(htr x hx).1.trans hle,(htr x hx).2.trans hle⟩

end PDEWeak
