import PDEWeak.LLZPrepareFirst

/-!
# A twice averaged potential with quantitative real Hessian bounds

The first radius r² yields the trace loss r^(-3σ). Averaging once more
at radius r³ bounds the Lipschitz seminorm of the Hessian. This smaller
second radius lets the gradient size alone control the additional error.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Metric Set InteriorCMA InteriorCMA.Regularity
open scoped ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace PDEWeak.LLZPrepare

variable {n : ℕ} {u f w : ComplexModel n → ℝ} {x : ComplexModel n}
    {σ D β L U r d : ℝ}
local notation "X" => ComplexModel n

def hessBound (n : ℕ) (D : ℝ) := 10 * (2 * (n:ℝ)+1) * D

def lipBound (n : ℕ) (D : ℝ) :=
  4 * ((Module.finrank ℝ (ComplexModel n):ℝ) + 1) * hessBound n D

private theorem error_power (hβ : β < 1) (hD : 0 < D) (hσ : σ ≤ 1/4)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    D * r^(-σ) * (r^2:ℝ) ^ (1+(1-σ)) ≤ D * r^β := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr.le, mul_assoc, ← Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
    (by linarith)) hD.le

private theorem hess_power (n : ℕ) (hr : 0 < r) :
    10 * (2 * (n:ℝ)+1) * (D * r^(-σ)) * (r^2:ℝ) ^ ((1-σ)-1) =
      hessBound n D * r^(-3*σ) := by
  unfold hessBound
  rw [← Real.rpow_two, ← Real.rpow_mul hr.le, mul_assoc, mul_assoc D,
    ← Real.rpow_add hr, show -σ + 2*((1-σ)-1) = -3*σ by ring, ← mul_assoc]

private theorem lip_power (n : ℕ) (hD : 0 < D) (hσ : σ ≤ 1/4)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    (4*((Module.finrank ℝ (ComplexModel n):ℝ)+1)/r^3) * (hessBound n D * r^(-3*σ)) ≤
      lipBound n D * r^(-10:ℝ) := by
  have hB : 0 ≤ lipBound n D := by unfold lipBound hessBound; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (show (-10:ℝ) ≤ -3*σ-3 by linarith)) hB)
  rw [Real.rpow_sub hr,show r^(3:ℝ) = r^3 by norm_cast]
  unfold lipBound
  exact le_of_eq (by ring)

private theorem second_inside (hr : 0 < r) (hr1 : r ≤ 1/4)
    (hx : x ∈ closedBall (0:X) 1) : closedBall x (r^3) ⊆ closedBall (0:X) (9/8) := by
  have ht : r^3 ≤ (1/4:ℝ)^3 := by gcongr
  intro z hz
  apply mem_closedBall.mpr
  linarith [mem_closedBall.mp hz,mem_closedBall.mp hx,dist_triangle z x 0]

private theorem second_error (hβ : β < 1) (hU : 0 ≤ U) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (hw : ContDiff ℝ 2 w)
    (hb : ∀ z ∈ closedBall (0:X) (9/8), ‖fderiv ℝ w z‖ ≤ U/r^2)
    (hx : x ∈ closedBall (0:X) 1) :
    |green w (r^3) x - w x| ≤ U*r^β := by
  have hi := second_inside hr hr1 hx
  have ht : 0 < r^3 := by positivity
  have hle (z : X) (hz : z ∈ closedBall x (r^3)) : |w z - w x| ≤ U*r^β := by
    have h := (convex_closedBall x (r^3)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hw.differentiable (by norm_num) p) (fun p hp => hb p (hi hp))
      (mem_closedBall_self ht.le) hz
    rw [Real.norm_eq_abs,← dist_eq_norm] at h
    calc
      _ ≤ U/r^2 * (r^3) := h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz)
        (by positivity))
      _ = U*r := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_one r).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_ge hr (by linarith) hβ.le)) hU
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    exact upper hw.continuous ht (fun z hz => sub_le_iff_le_add.mp
      (abs_sub_le_iff.mp (hle z hz)).1)
  apply sub_le_comm.mp
  exact lower hw.continuous ht (fun z hz => sub_le_comm.mp (abs_sub_le_iff.mp (hle z hz)).2)

theorem twice (hn : 0 < n) (hβ : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (hU : 0 ≤ U)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1/4) (hr : 0 < r) (hr1 : r ≤ 1/4)
    (hs : BTSolution (interiorBall 0) u f)
    (hg : GradientBound u (ball 0 2) (1-σ) (D*r^(-σ)))
    (hv : ∀ z ∈ ball 0 2, ‖fderiv ℝ u z‖ ≤ U/r^2)
    (hh : ∀ z ∈ ball 0 2, ∀ y ∈ ball 0 2, |f z - f y| ≤ L * dist y z ^ β)
    (hd : 0 ≤ d) (hdf : ∀ z ∈ ball 0 2, d ≤ root f z) :
    ∃ v : X → ℝ, ContDiff ℝ 2 v ∧ ∀ x ∈ closedBall (0:X) 1,
      (complexHessian v x).PosSemidef ∧ d^n ≤ (complexHessian v x).det.re ∧
      |v x - u x| ≤ (U+D)*r^β ∧ ‖fderiv ℝ v x‖ ≤ U/r^2 ∧
      ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ hessBound n D * r^(-3*σ) ∧
      ∀ y ∈ closedBall (0:X) 1, ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤
        lipBound n D * r^(-10:ℝ) * dist y x := by
  have hr' : r ≤ 1 := by linarith
  have ht : 0 < r^3 := by positivity
  have hK : 0 < D*r^(-σ) := by positivity
  obtain ⟨w,hw,hw'⟩ := first hn (by linarith : 0 < 1-σ) (by linarith) hβ hK
    hr hr1 hs hg hv hh hd hdf
  have hgrad (z) (hz : z ∈ closedBall (0:X) (9/8)) := (hw' z hz).2.2.2.1
  have hhess (x) (hx : x ∈ closedBall (0:X) 1) (z) (hz : z ∈ closedBall x (r^3)) :
      ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ hessBound n D * r^(-3*σ) :=
    (hw' z (second_inside hr hr1 hx hz)).2.2.2.2.trans_eq (hess_power n hr)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw2 := (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  refine ⟨_,green_two hw1 ht,?_⟩
  intro x hx
  have hi := second_inside hr hr1 hx
  obtain ⟨hp,hdet⟩ := green_floor hn hw ht hd (fun z hz => (hw' z (hi hz)).1)
    (fun z hz => (hw' z (hi hz)).2.1)
  refine ⟨hp,hdet,?_,?_,?_,?_⟩
  · rw [add_mul]
    exact (abs_sub_le _ (w x) _).trans (add_le_add
      (second_error hβ1 hU hr hr1 hw hgrad hx)
      ((hw' x (hi (mem_closedBall_self ht.le))).2.2.1.trans
        (error_power hβ1 hD hσ1 hr hr')))
  · rw [green_gradient hw1 ht]
    exact G_norm (hw1.continuous_fderiv one_ne_zero) ht (fun z hz => hgrad z (hi hz))
  · rw [green_hessian hw ht]
    exact G_norm hw2 ht (hhess x hx)
  intro y hy
  rw [green_hessian hw ht]
  have hpos : 0 ≤ hessBound n D * r^(-3*σ) := by unfold hessBound; positivity
  exact (G_lipschitz hw2 ht hpos (hhess x hx) (hhess y hy)).trans
    (mul_le_mul_of_nonneg_right (lip_power n hD hσ1 hr hr') dist_nonneg)

end PDEWeak.LLZPrepare
