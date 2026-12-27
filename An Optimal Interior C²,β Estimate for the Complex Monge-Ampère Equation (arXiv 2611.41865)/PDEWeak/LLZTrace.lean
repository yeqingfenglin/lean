import PDEWeak.LLZTraceIteration

/-!
# Uniform interior trace and inverse trace of the frozen solution

The Hessian of the auxiliary solution may initially grow with any fixed
polynomial loss. Finitely many iterations replace that exponent by one
depending only on the loss of the comparison trace and the dimension.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Metric Set InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open scoped ComplexOrder ContDiff
noncomputable section
namespace PDEWeak
open Trace

variable {n : ℕ} {m : ℝ}
local notation "X" => ComplexModel n

theorem llz_trace (hn : 2 ≤ n) (hm : 0 < m) (M : ℝ) {D β σ : ℝ}
    (hD : 1 ≤ D) (hβ : 0 < β) (P : ℕ) (hσ : 0 < σ)
    (hsmall : 3*(n:ℝ)*σ ≤ β/2) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ r b : ℝ, 0 < r → r ≤ ρ → m ≤ b → b ≤ M →
      ∀ v w : X → ℝ, ContDiff ℝ ∞ v →
      (∀ x ∈ ball (0:X) (1/4), (complexHessian v x).PosDef ∧
        (complexHessian v x).det.re = b) →
      (∀ x ∈ ball (0:X) (1/4), ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ D*r^(-(P:ℝ))) →
      ContDiffOn ℝ 2 w (ball (0:X) (1/4)) →
      (∀ x ∈ ball (0:X) (1/4), (complexHessian w x).PosDef ∧
        b ≤ (complexHessian w x).det.re ∧ (complexHessian w x).trace.re ≤ D*r^(-3*σ)) →
      (∀ x ∈ ball (0:X) (1/4), |v x-w x| ≤ D*r^β) →
      ∀ x ∈ closedBall (0:X) (1/8),
        (complexHessian v x).trace.re ≤ C*r^(-3*(n:ℝ)^3*σ) ∧
        ((complexHessian v x)⁻¹).trace.re ≤ C*r^(-3*(n:ℝ)^3*σ) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := one_pos.trans_le hn1
  have hM : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  have hD' := one_pos.trans_le hD
  have hA : 0 < mainConstant n m (max 1 M) D := by unfold mainConstant; positivity
  obtain ⟨d,hd,h⟩ := remove_power (0:X) hA (mul_pos hn0 hD')
    (by positivity : 0 ≤ 3*(n:ℝ)^2*σ) (half_pos hβ) P
  obtain ⟨L,hL,hF⟩ := h _ (show 0 < 8*D*D^n/(m*d^2) by positivity)
  let A := max 1 L
  have hA' : 1 ≤ A := le_max_left _ _
  let C := max A ((n:ℝ)/m*A^n)
  refine ⟨C,1,hA'.trans (le_max_left _ _),one_pos,le_rfl,?_⟩
  intro r b hr hr1 hb hb' v w hv he hess hw hw' herr x hx
  have hκ : 0 < floorValue n m D σ r := by unfold floorValue; positivity
  have hf (y : X) (hy : y ∈ ball (0:X) (1/4)) :=
    comparison_floor hD hσ hr hr1 (hw' y hy).1 hm (hb.trans (hw' y hy).2.1) (hw' y hy).2.2
  have hinit (y : X) (hy : y ∈ ball (0:X) (1/4)) :
      T v y ≤ ((n:ℝ)*D)*r^(-(P:ℝ)) := by
    rw [mul_assoc]
    exact (trace_real_bound v y).trans (mul_le_mul_of_nonneg_left (hess _ hy) hn0.le)
  have hstep (p : X) (hsub : closedBall p d ⊆ ball (0:X) (1/4)) (U : ℝ) (hU : 0 < U)
      (hsup : ∀ z ∈ closedBall p d, T v z ≤ U) :=
    (local_trace hv he hw hf herr hκ hM (hb'.trans (le_max_right _ _)) hd hU hsub hsup).trans
      (add_le_add (scale_main hD hσ hr hr1 hm hM)
        (mul_le_mul_of_nonneg_right (scale_error hD hr hr1 hd hm hsmall) hU.le))
  have ht := (hF r hr hr1 (T v) hinit hstep x hx).trans
    (mul_le_mul_of_nonneg_right (show L ≤ A from le_max_right _ _) (by positivity))
  have hx' : x ∈ ball (0:X) (1/4) := closedBall_subset_ball (by norm_num : (1:ℝ)/8 < 1/4) hx
  constructor
  · refine ht.trans (mul_le_mul (show A ≤ C from le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_) (by positivity)
      (zero_le_one.trans (hA'.trans (le_max_left _ _))))
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (show 2 ≤ 3 by decide)) hσ.le
    linarith
  have h1 := he x hx'
  have hi := trace_inv h1.1 hm (one_le_mul_of_one_le_of_one_le hA'
    (neg_one_le hr hr1 (neg_nonpos.mpr (by positivity : 0 ≤ 3*(n:ℝ)^2*σ))))
    (hb.trans h1.2.ge) ht
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,← mul_assoc,
    show -(3*(n:ℝ)^2*σ)*(n:ℝ) = -3*(n:ℝ)^3*σ by ring] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end PDEWeak
