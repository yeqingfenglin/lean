import PDEWeak.DoMatrix

/-!
# The time weight in the gradient estimate

The determinant bound permits a singular term of order 1/τ inside
the nth power. At a positive maximum, multiplication by τⁿ controls
the directional derivative that occurs in the contact inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace PDEWeak

/-- A uniform bound for the weighted gradient test at a contact point. -/
noncomputable def doGradientConstant (n : ℕ) (M K A : ℝ) : ℝ :=
  (1+4*M^2) * (2*(A*(2*M*n + 2*M^2 + n*K))^n + 1) + 4*M

theorem doGradientConstant_pos (n : ℕ) {M K A : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hA : 0 < A) :
    0 < doGradientConstant n M K A := by
  unfold doGradientConstant
  positivity

private theorem weighted_trace {n : ℕ} {τ M K A P R J : ℝ}
    (ht : 0 < τ) (ht' : τ ≤ 1) (hM : 0 < M) (hA : 0 < A)
    (hp : 0 ≤ P) (hp' : P ≤ 2*M) (hr : 0 ≤ R)
    (hr' : R ≤ 2*M^2 + (n:ℝ)*K/τ)
    (hJ : J ≤ A^n * (P*(n:ℝ)+R)^n) :
    (τ^n)^2 * J ≤ (A*(2*M*n + 2*M^2 + n*K))^n := by
  have htP : τ * P ≤ 2*M := (mul_le_of_le_one_left hp ht').trans hp'
  have htR : τ * R ≤ 2*M^2 + n*K := by
    have h := mul_le_mul_of_nonneg_left hr' ht.le
    rw [mul_add,mul_div_cancel₀ _ ht.ne'] at h
    exact h.trans (add_le_add (mul_le_of_le_one_left (by positivity) ht') le_rfl)
  have htPR : τ^2 * (P*(n:ℝ)+R) ≤ 2*M*n + 2*M^2 + n*K := by
    have hz : 0 ≤ P * (n:ℝ) + R := by positivity
    calc
      _ ≤ τ * (P*(n:ℝ)+R) := mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_left ht.le ht') hz
      _ = (τ * P) * n + τ * R := by ring
      _ ≤ 2*M*n + (2*M^2 + n*K) := add_le_add
        (mul_le_mul_of_nonneg_right htP (Nat.cast_nonneg n)) htR
      _ = _ := by ring
  calc
    _ ≤ (τ^n)^2 * (A^n * (P*(n:ℝ)+R)^n) := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
    _ = (A * (τ^2 * (P*(n:ℝ)+R)))^n := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htPR hA.le) _

private theorem weighted_direction {z J C r g : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (hj : z^2 * J ≤ C) (hg : g^2 ≤ 2*J*r^2) :
    |z*g| ≤ (2*C+1)*r := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (2*C+1)*r)).mp
  rw [sq_abs,mul_pow,mul_pow]
  calc
    _ ≤ z^2 * (2*J*r^2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = 2*(z^2 * J)*r^2 := by ring
    _ ≤ (2*C+1)^2*r^2 := mul_le_mul_of_nonneg_right
      (by nlinarith only [hj,hc,sq_nonneg C]) (sq_nonneg _)

/-- Eliminate the contact variables, leaving only the dimension, the
amplitude and the constants in the determinant and time estimates. -/
theorem do_weighted_bound {n : ℕ} {τ M K A P R J L u D g r i k : ℝ}
    (ht : 0 < τ) (ht' : τ ≤ 1) (hM : 0 < M) (hK : 0 < K) (hA : 0 < A)
    (hp : 0 ≤ P) (hp' : P ≤ 2*M) (hr : 0 ≤ R)
    (hr' : R ≤ 2*M^2 + (n:ℝ)*K/τ)
    (hJ : J ≤ A^n * (P*(n:ℝ)+R)^n) (hg : g^2 ≤ 2*J*r^2)
    (hu : |u| ≤ M) (hD : 0 < D) (hD' : D ≤ 2*M) (hi : |i| ≤ r)
    (hk : 1 ≤ k) (hr0 : 0 < r) (hL : 0 ≤ L)
    (hcontact : (L/τ^n) * r * k ≤ (1-2*D*u)*g - 2*D*i) :
    L ≤ doGradientConstant n M K A := by
  let C := (A*(2*M*n + 2*M^2 + n*K))^n
  have hC : 0 ≤ C := by unfold C; positivity
  have htrace := weighted_trace ht ht' hM hA hp hp' hr hr' hJ
  have hd := weighted_direction hC hr0 htrace hg
  have hcoeff : |1-2*D*u| ≤ 1 + 4*M^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (by positivity : 0 < 2*D)]
    have hprod := mul_le_mul hD' hu (abs_nonneg _) (by positivity)
    linarith only [hprod]
  have h₁ : (1-2*D*u)*(τ^n*g) ≤ (1+4*M^2)*((2*C+1)*r) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hcoeff hd (abs_nonneg _) (by positivity)
  have h₂ : -(τ^n*(2*D*i)) ≤ 4*M*r := by
    have hi' := neg_le_abs i |>.trans hi
    have hp' := mul_le_mul_of_nonneg_left hi' hD.le
    have hDr := mul_le_mul_of_nonneg_right hD' hr0.le
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hp',hDr] : -(2*D*i) ≤ 4*M*r)
      (pow_nonneg ht.le n)).trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht'))
  apply le_of_mul_le_mul_right _ hr0
  calc
    L*r ≤ L*r*k := le_mul_of_one_le_right (mul_nonneg hL hr0.le) hk
    _ = τ^n * ((L/τ^n)*r*k) := by field_simp
    _ ≤ τ^n * ((1-2*D*u)*g - 2*D*i) := mul_le_mul_of_nonneg_left hcontact (pow_nonneg ht.le n)
    _ ≤ doGradientConstant n M K A * r := by
      change _ ≤ ((1+4*M^2)*(2*C+1) + 4*M) * r
      linarith only [h₁,h₂]

end PDEWeak
