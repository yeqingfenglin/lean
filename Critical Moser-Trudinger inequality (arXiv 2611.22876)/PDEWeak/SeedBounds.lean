import PDEWeak.FixedComparison
import KEBall.DirichletCompactness

/-!
# Derivative bounds for the initial smooth Dirichlet solve

The normalization in this solve is fixed independently of the mollified
potential. The logarithm of the density therefore has derivatives equal
to those of the input multiplied by the negative exponent. The KE-ball
boundary and interior estimates retain the first two powers of the inverse
mollification radius.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Metric Set
open scoped ComplexOrder ContDiff
open KEBall

namespace PDEWeak

variable {n : ℕ} {γ Z M : ℝ}

/-- Rescale the two Dirichlet estimates, including the boundary Hessian
term quadratic in the first derivative of the log density. -/
private theorem seed_scale (hn : 0 < n) {a b L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      2*b + ((L/δ + 1) / n)*b ≤ C / δ ∧
      2*b + 4*b*((3*(L/δ)+1)/n) +
        (2*b + 4*(b^n/a^(n-1) + (b*((3*(L/δ)+1)/n))^2/(4*a))) +
        ((L/δ^2 + 1)/n)*b ≤ C / δ^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := 2*b + ((L + 1) / n)*b
  let d := 2*b + 4*b*((3*L+1)/n) +
    (2*b + 4*(b^n/a^(n-1) + (b*((3*L+1)/n))^2/(4*a))) + ((L + 1)/n)*b
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max c d,hc.trans_le (le_max_left _ _),?_⟩
  intro δ hδ hδ'
  have hδ₂ : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ'
  constructor
  · rw [le_div_iff₀ hδ]
    apply le_trans _ (le_max_left _ _)
    calc
      _ = 2*b*δ + ((L+δ)/n)*b := by field_simp
      _ ≤ c := by
        unfold c
        exact add_le_add (mul_le_of_le_one_right (by positivity) hδ')
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (add_le_add le_rfl hδ') hn'.le) hb.le)
  · rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    apply le_trans _ (le_max_right _ _)
    calc
      _ = 2*b*δ^2 + 4*b*((3*L+δ)/n)*δ +
          (2*b*δ^2 + 4*(b^n/a^(n-1)*δ^2 + (b*((3*L+δ)/n))^2/(4*a))) +
          ((L+δ^2)/n)*b := by field_simp
      _ ≤ d := by
        have h₁ := mul_le_of_le_one_right (show 0 ≤ 2*b by positivity) hδ₂
        have h₂ := mul_le_of_le_one_right (show 0 ≤ b^n/a^(n-1) by positivity) hδ₂
        have h₃ : 4*b*((3*L+δ)/n)*δ ≤ 4*b*((3*L+1)/n) := by
          apply (mul_le_of_le_one_right (by positivity) hδ').trans
          gcongr
        have h₄ : (b*((3*L+δ)/n))^2/(4*a) ≤ (b*((3*L+1)/n))^2/(4*a) := by gcongr
        have h₅ : ((L+δ^2)/n)*b ≤ ((L+1)/n)*b := by gcongr
        unfold d
        linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Uniform bounds on all smooth seed solves for a fixed normalization.
No boundary trace or plurisubharmonicity is required of the mollified
input. -/
theorem seed_bounds (hn : 0 < n) (hγ : 0 < γ) (hZ : 0 < Z) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r v : E n → ℝ,
      ContDiff ℝ ∞ r → SmoothBall v →
      (∀ x ∈ unitBall n, (complexHessian v x).det.re = Real.exp (-γ * r x) / Z) →
      (∀ x ∈ closedUnitBall n, |r x| ≤ M) →
      (∀ x ∈ closedUnitBall n, ‖fderiv ℝ r x‖ ≤ M / δ) →
      (∀ x ∈ closedUnitBall n, ‖realHessian r x‖ ≤ M / δ^2) →
      (∀ x ∈ closedUnitBall n, ‖fderiv ℝ v x‖ ≤ C / δ) ∧
      (∀ x ∈ closedUnitBall n, ‖realHessian v x‖ ≤ C / δ^2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := Real.exp ((-γ*M - Real.log Z) / n)
  let b := Real.exp ((γ*M - Real.log Z) / n)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hp (s : ℝ) : Real.exp ((s - Real.log Z) / n)^n = Real.exp s / Z := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne', Real.exp_sub, Real.exp_log hZ]
  obtain ⟨C,hC,hscale⟩ := seed_scale hn ha hb (mul_pos hγ hM)
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ' r v hr hv heq hrM hgrad hhess
  let f (x : E n) := Real.exp (-γ * r x) / Z
  have hv' : SmoothNear (closedUnitBall n) v :=
    ⟨univ,isOpen_univ,subset_univ _,hv.smooth.contDiffOn⟩
  have hf : SmoothNear (closedUnitBall n) f :=
    ⟨univ,isOpen_univ,subset_univ _,(((contDiff_const.mul hr).exp).div_const Z).contDiffOn⟩
  have hd (x : E n) (hx : x ∈ unitBall n) : a^n ≤ f x ∧ f x ≤ b^n := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hrM x (ball_subset_closedBall hx))
    unfold a b f
    rw [hp,hp]
    exact ⟨div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hγ.le))) hZ.le,
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hl,hγ])) hZ.le⟩
  have hlog : (fun x => Real.log (f x)) = (fun x => -γ * r x - Real.log Z) := by
    funext x
    unfold f
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  have hfirst : fderiv ℝ (fun y => Real.log (f y)) = fun y => (-γ) • fderiv ℝ r y := by
    rw [hlog]
    funext x
    rw [fderiv_sub_const, fderiv_const_mul (hr.differentiable (by simp) x)]
  have hsecond (x : E n) :
      realHessian (fun y => Real.log (f y)) x = (-γ) • realHessian r x := by
    unfold realHessian
    rw [hfirst, fderiv_fun_const_smul ((hr.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x)]
  have hlog₁ (x : E n) (hx : x ∈ unitBall n) :
      ‖fderiv ℝ (fun y => Real.log (f y)) x‖ ≤ γ*M / δ := by
    rw [hfirst, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hgrad x (ball_subset_closedBall hx)) hγ.le
  have hlog₂ (x : E n) (hx : x ∈ unitBall n) (z : E n) (hz : ‖z‖ = 1) :
      -(γ*M / δ^2) ≤ realHessian (fun y => Real.log (f y)) x z z := by
    have hrs := ((realHessian r x z).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((realHessian r x).le_opNorm z) (norm_nonneg z))
    rw [hz,mul_one,mul_one,Real.norm_eq_abs] at hrs
    have hle := (le_abs_self _).trans (hrs.trans (hhess x (ball_subset_closedBall hx)))
    rw [hsecond, mul_div_assoc]
    simp only [_root_.smul_apply, smul_eq_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hle hγ.le
  have hs := hscale δ hδ hδ'
  have h₁ := norm_fderiv_le_of_dirichlet_det hn hv' hf hv.zero hv.pos heq ha hb
    (show 0 ≤ γ*M/δ by positivity) hd hlog₁
  have hbd (x : E n) (hx : x ∈ unitSphere n) (z : E n) (hz : ‖z‖ = 1) :=
    abs_realHessian_self_le_on_sphere_of_dirichlet_det hn hv' hf hv.zero hv.pos heq
      ha hb (show 0 ≤ γ*M/δ by positivity) hd hlog₁ hx hz
  have h₂ := abs_realHessian_self_le_of_dirichlet_det hn hv' hf hv.zero hv.pos heq ha hb
    (show 0 ≤ γ*M/δ^2 by positivity) hd hbd hlog₂
  exact ⟨fun x hx => (h₁ x hx).trans hs.1,fun x hx =>
    norm_realHessian_le_of_unit_test hv.smooth.contDiffAt (by positivity)
      (fun z hz => (h₂ x hx z hz).trans hs.2)⟩

end PDEWeak
