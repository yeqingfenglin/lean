import KEBall.MoserTrudingerGibbsGradientUniform

/-!
# Bounds for a single elliptic Gibbs step

The density, trace, and boundary estimates used in the KE-ball Gibbs
iteration also apply to an isolated pair. In particular, the input and
output need not belong to a family with a common energy bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Metric Set
open scoped ComplexOrder ContDiff Laplacian
open KEBall KEBall.Cegrell KEBall.MoserTrudinger

namespace PDEWeak

variable {n : ℕ} {γ B : ℝ} {q v : E n → ℝ}

/-- A smooth solution of the Gibbs Dirichlet problem with specified input.
The amplitude bound concerns only the input. -/
structure GibbsStep (γ B : ℝ) (q v : E n → ℝ) : Prop where
  hq : ContDiff ℝ ∞ q
  hv : ContDiff ℝ ∞ v
  hq0 : ∀ x ∈ unitSphere n, q x = 0
  hv0 : ∀ x ∈ unitSphere n, v x = 0
  hqP : ∀ x ∈ unitBall n, (complexHessian q x).PosSemidef
  hvP : ∀ x ∈ unitBall n, (complexHessian v x).PosDef
  hEq : ∀ x ∈ unitBall n, (complexHessian v x).det.re = gibbsDensity γ q x
  hqB : ∀ x ∈ closedUnitBall n, -B ≤ q x ∧ q x ≤ 0

theorem GibbsStep.near (h : GibbsStep γ B q v) : SmoothNear (closedUnitBall n) v :=
  ⟨univ, isOpen_univ, subset_univ _, h.hv.contDiffOn⟩

/-- The same pair of bounds for the density works for every step. -/
theorem gibbs_step_density (hn : 0 < n) (hγ : 0 < γ) (B : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ q v : E n → ℝ, GibbsStep γ B q v →
      ∀ x ∈ closedUnitBall n, a^n ≤ gibbsDensity γ q x ∧ gibbsDensity γ q x ≤ b^n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp (t : ℝ) : Real.exp (t / n)^n = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  refine ⟨Real.exp (-(γ*B)/n), Real.exp ((γ*B)/n), Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro q v h x hx
  rw [hp, hp]
  exact gibbsDensity_bounds_of_nonpositive_bounded hn hγ.le h.hq.continuous.continuousOn h.hqB x hx

/-- The quadratic barriers also give a linear decay estimate independent
of any gradient bound. -/
theorem GibbsStep.linear_barrier (h : GibbsStep γ B q v) (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x ∈ closedUnitBall n, a^n ≤ gibbsDensity γ q x ∧ gibbsDensity γ q x ≤ b^n) :
    ∀ x ∈ closedUnitBall n, ‖v x‖ ≤ (2*b) * (1 - ‖x‖) := by
  have hbar := quadratic_and_boundarySlope_bounds hn h.near
    (fun x hx => (h.hvP x hx).posSemidef) h.hv0 ha hb
    (fun x hx => by rw [h.hEq x hx]; exact hd x (ball_subset_closedBall hx))
  intro x hx
  obtain ⟨hlo,hhi⟩ := hbar.1 x hx
  have hnonpos : v x ≤ 0 := hhi.trans (mul_nonpos_of_nonneg_of_nonpos ha.le
    (by nlinarith [mem_closedBall_zero_iff.mp hx, norm_nonneg x]))
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
  nlinarith only [hlo, mul_nonneg hb.le (sq_nonneg (‖x‖ - 1))]

/-- The Poisson source bound is quadratic in the input gradient. -/
theorem gibbs_step_poisson (hn : 0 < n) (hγ : 0 < γ) (B : ℝ) :
    ∃ b T : ℝ, 0 < b ∧ 0 < T ∧ ∀ q v : E n → ℝ, GibbsStep γ B q v →
      (∀ x ∈ closedUnitBall n, ‖v x‖ ≤ b * (1 - ‖x‖)) ∧
      ∀ G : ℝ, 0 ≤ G → (∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G) →
        ∀ x ∈ unitBall n, ‖Δ v x‖ ≤ T * (1 + G^2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,b,ha,hb,hd⟩ := gibbs_step_density hn hγ B
  obtain ⟨T,hT,ht⟩ := exists_uniform_trace_bound_of_gibbs_density (B := B) hn hγ.le ha hb
  refine ⟨2*b,4*T,by positivity,by positivity,?_⟩
  intro q v h
  refine ⟨h.linear_barrier hn ha hb (hd q v h),?_⟩
  intro G hG hg x hx
  have htr := ht v q h.hv h.hq h.hv0 h.hq0 h.hvP h.hqP h.hEq
    (fun z hz => hd q v h z (ball_subset_closedBall hz)) (fun z hz => (h.hqB z hz).1)
    G hG (fun z hz => hg z (ball_subset_closedBall hz)) x (ball_subset_closedBall hx)
  have hpos := (dirichlet_posDef_trace_re_pos (h.hvP x hx)).le
  rw [euclideanLaplacian_eq_four_complexHessian_trace_re h.hv.contDiffAt,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hpos)]
  linarith only [htr]

end PDEWeak
