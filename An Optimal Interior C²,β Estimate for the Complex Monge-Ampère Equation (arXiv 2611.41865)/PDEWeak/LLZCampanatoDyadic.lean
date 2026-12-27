import PDEWeak.DyadicScale
import PDEWeak.LLZCampanatoTaylor

/-!
# Limits of polynomial coefficients on nested balls

Consecutive polynomials differ by at most the sum of their errors
on the smaller ball, giving summable bounds for both coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter Metric
open scoped Topology
noncomputable section
namespace PDEWeak.Campanato

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x : E} {β C R : ℝ}

/-- Absorb the error at the centre into the constant coefficient. -/
theorem Approx.center {r K : ℝ} (h : Approx u x r K) (hr : 0 < r) :
    ∃ (A : E →L[ℝ] ℝ) (P : Hess E), (∀ v w, P v w = P w v) ∧
      ∀ y ∈ closedBall x r, |u y-poly (u x) A P (y-x)| ≤ 2*K := by
  obtain ⟨c,A,P,hP,hc⟩ := h
  refine ⟨A,P,hP,?_⟩
  intro y hy
  have he := hc x (mem_closedBall_self hr.le)
  simp only [poly,sub_self,map_zero,mul_zero,add_zero,abs_le] at he
  have hh := hc y hy
  rw [poly,abs_le] at hh ⊢
  constructor <;> linarith

theorem coefficient_step {r : ℝ} (hβ : 0 < β) (hC : 0 < C) (hr : 0 < r)
    {A B : E →L[ℝ] ℝ} {P Q : Hess E}
    (hp : ∀ v w, P v w = P w v) (hq : ∀ v w, Q v w = Q w v)
    (h1 : ∀ y ∈ closedBall x r, |u y-poly (u x) A P (y-x)| ≤ 2*(C*r^(2+β)))
    (h2 : ∀ y ∈ closedBall x (r/2), |u y-poly (u x) B Q (y-x)| ≤ 2*(C*(r/2)^(2+β))) :
    ‖B-A‖ ≤ 8*C*r^(1+β) ∧ ‖Q-P‖ ≤ 64*C*r^β := by
  have hcomp (z : E) (hz : ‖z‖ ≤ r/2) :
      |poly (u x) A P ((0:E)+z)-poly (u x) B Q z| ≤ 4*(C*r^(2+β)) := by
    have hz' : x+z ∈ closedBall x (r/2) := by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    have hA := h1 _ (closedBall_subset_closedBall (half_le_self hr.le) hz')
    have hB := (h2 _ hz').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (half_pos hr).le (half_le_self hr.le) (by positivity)) hC.le)
        (by norm_num))
    rw [add_sub_cancel_left,abs_le] at hA hB
    rw [zero_add,abs_le]
    constructor <;> linarith
  obtain ⟨hA,hB⟩ := compare_coeff (half_pos hr) (by positivity) hp hq 0 hcomp
  rw [map_zero,sub_zero] at hA
  refine ⟨hA.trans_eq ?_,hB.trans_eq ?_⟩
  · rw [Real.rpow_add hr,Real.rpow_two,Real.rpow_add hr,Real.rpow_one]
    field_simp
    ring
  · rw [Real.rpow_add hr,Real.rpow_two]
    field_simp
    ring

end PDEWeak.Campanato
