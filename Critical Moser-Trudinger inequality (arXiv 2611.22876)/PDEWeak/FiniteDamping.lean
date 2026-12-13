import PDEWeak.FixedStep
import PDEWeak.StepGradient
import PDEWeak.StepHessian

/-! # Finite inverse iteration near an arbitrary fixed point

The allowed loss in uniform approximation is K, independent of the
derivative estimates. We choose the contraction of the derivative bounds
after fixing K. The number of steps depends on the desired accuracy.
No infinite orbit or bound for its energy is required. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {γ : ℝ} {w v q : E n → ℝ}

theorem finite_damping {P : ℝ → ℝ → Prop} {K D C η : ℝ} {p : ℕ}
    (hK : 1 ≤ K) (hD : 0 < D) (hC : 0 < C)
    (mono : ∀ e a b : ℝ, a ≤ b → P e a → P e b)
    (seed : ∀ e : ℝ, 0 < e → e ≤ η → P e (D / e^p))
    (step : ∀ e R : ℝ, 0 < e → e ≤ η → P (e/K) R →
      P e (C + (1/(2*K^p))*R)) :
    ∀ e : ℝ, 0 < e → e ≤ η → P e (2*C+1) := by
  have hk : 0 < K := by linarith
  have hk' : 1 ≤ K^p := one_le_pow₀ hK
  have h (j : ℕ) : ∀ e : ℝ, 0 < e → e ≤ η →
      P e (2*C + D / e^p * (1/2)^j) := by
    induction j with
    | zero =>
      intro e he hη
      exact mono e _ _ (by rw [pow_zero,mul_one]; linarith) (seed e he hη)
    | succ j ih =>
      intro e he hη
      apply mono e _ _ _ (step e _ he hη (ih (e/K) (by positivity)
        ((div_le_self he.le hK).trans hη)))
      have hc : (1/(2*K^p))*(2*C) ≤ C := by
        rw [one_div,inv_mul_le_iff₀ (by positivity)]
        nlinarith
      rw [mul_add,pow_succ,div_pow]
      have heq : 1 / (2*K^p) * (D/(e^p/K^p) * (1/2)^j) =
          D / e^p * ((1/2)^j * (1/2)) := by field_simp
      rw [heq]
      linarith
  intro e he hη
  have ht : Tendsto (fun j : ℕ => D / e^p * (1/2 : ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (D / e^p)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  exact mono _ _ _ (add_le_add_right (le_of_lt hj) _) (h j e he hη)

/-- R bounds the squared gradient. The constant W is chosen once for all
iterations to account for the gradient term in the Hessian estimate. -/
structure BallControl (W R : ℝ) (q : E n → ℝ) : Prop where
  data : SmoothBall q
  grad : ∃ G : ℝ, 0 ≤ G ∧ G^2 ≤ R ∧ ∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G
  hess : ∀ x ∈ closedUnitBall n, ‖realHessian q x‖ ≤ W*R

theorem BallControl.mono {W R S : ℝ} (hq : BallControl W R q) (hW : 0 ≤ W)
    (h : R ≤ S) : BallControl W S q := by
  obtain ⟨G,hG,hG',hg⟩ := hq.grad
  exact ⟨hq.data,⟨G,hG,hG'.trans h,hg⟩,
    fun x hx => (hq.hess _ hx).trans (mul_le_mul_of_nonneg_left h hW)⟩

theorem control_next (hn : 0 < n) (hw : FixedDatum γ w) {B σ : ℝ} (hB : 0 < B)
    (hs : 0 < σ) (hs' : σ ≤ 1) :
    ∃ W C η : ℝ, 1 ≤ W ∧ 0 < C ∧ 0 < η ∧
      ∀ q v : E n → ℝ, GibbsStep γ B q v →
        (∀ x ∈ closedUnitBall n, |v x - w x| ≤ η) →
        ∀ R : ℝ, BallControl W R q → BallControl W (C+σ*R) v := by
  obtain ⟨a,η,ha,hη,hg⟩ := gibbs_step_gradient hn hw.pos hB hw.cont.continuousOn
    (show 0 < σ/2 by positivity)
  obtain ⟨b,hb,hh⟩ := gibbs_step_hessian hn hw.pos hB (show 0 < σ/2 by positivity)
  let W := 1+2*b/σ
  have hW : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  let C := 2*a^2+b*(1+2*a^2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨W,C,η,hW,hC,hη,?_⟩
  intro q v step hnear R hq
  obtain ⟨G,hG,hG',hgrad⟩ := hq.grad
  have hR := (sq_nonneg G).trans hG'
  let F := a + σ/2*G
  have hF : 0 ≤ F := by unfold F; positivity
  have hv := hg q v step hnear G hG hgrad
  have hsq : F^2 ≤ 2*a^2+σ*R := by
    have ht : 2*(σ/2*G)^2 ≤ σ*R := by
      nlinarith only [mul_le_mul_of_nonneg_left hG' hs.le,
        mul_le_mul_of_nonneg_right (show σ^2 ≤ 2*σ by nlinarith) (sq_nonneg G)]
    unfold F
    nlinarith only [ht,sq_nonneg (a - σ/2*G)]
  refine ⟨⟨step.hv,step.hv0,step.hvP⟩,⟨F,hF,hsq.trans
    (add_le_add_left (le_add_of_nonneg_right (by positivity : 0 ≤ b*(1+2*a^2))) _),hv⟩,?_⟩
  have hmax : (max G F)^2 ≤ 2*a^2+R := by
    rcases le_total G F with h|h
    · rw [max_eq_right h]
      exact hsq.trans (by nlinarith)
    · rw [max_eq_left h]
      nlinarith
  intro x hx
  refine (hh q v step (max G F) (W*R) (le_max_of_le_left hG) (by positivity)
    (fun y hy => (hgrad y hy).trans (le_max_left _ _))
    (fun y hy => (hv y hy).trans (le_max_right _ _)) hq.hess x hx).trans ?_
  have hws : 2*b ≤ W*σ := by
    unfold W
    rw [add_mul,div_mul_cancel₀ _ hs.ne']
    linarith
  have hcb : b*(1+2*a^2) ≤ W*C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2*a^2)).trans (le_mul_of_one_le_left hC.le hW)
  nlinarith only [hcb,mul_le_mul_of_nonneg_right hws hR,mul_le_mul_of_nonneg_left hmax hb.le]

end PDEWeak
