import KEBall.DiscPolynomialPoisson
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Algebra

/-!
# Polynomial disc solves for an exponential density

Apply the truncated exponential series to the polynomial approximations
of the potential. Differentiating the truncation removes one term, so the
series for the values and gradients converge uniformly on the closed disc.
Each resulting polynomial is the exact Laplacian of a polynomial with
zero boundary values.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped ContDiff Laplacian Topology
open KEBall KEBall.DiscPolynomial

noncomputable section
namespace PDEWeak

local notation "Poly" => MvPolynomial (Fin 2) ℝ

private def expSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x^k / k.factorial

private theorem expSum_succ (n : ℕ) (x : ℝ) :
    expSum (n+1) x = expSum n x + x^n/n.factorial :=
  Finset.sum_range_succ _ _

private theorem expSum_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (expSum (n+1)) (expSum n x) x := by
  induction n with
  | zero =>
    rw [show expSum 1 = fun _ => 1 by funext r; simp [expSum]]
    simpa [expSum] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hd : HasDerivAt (fun y : ℝ => y^(n+1)/(n+1).factorial) (x^n/n.factorial) x := by
      have h := ((hasDerivAt_id' x).fun_pow (n+1)).div_const ((n+1).factorial : ℝ)
      have he : ((n+1:ℕ) : ℝ)*x^(n+1-1)*1 / ((n+1).factorial : ℝ) = x^n/n.factorial := by
        rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_one]
        field_simp
      rw [he] at h
      exact h
    rw [expSum_succ n x]
    exact (ih.add hd).congr_of_eventuallyEq (Eventually.of_forall (expSum_succ (n+1)))

private theorem expSum_uniform (M : ℝ) :
    TendstoUniformlyOn expSum Real.exp atTop (closedBall (0:ℝ) M) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  apply tendstoUniformlyOn_tsum_nat (f := fun n x => x^n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial M)
  intro n x hx
  rw [norm_div, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) n) (by positivity)

private theorem expSum_moving {q : ℕ → E 1 → ℝ} {w : E 1 → ℝ}
    (hu : TendstoUniformlyOn q w atTop (closedUnitBall 1))
    (hw : ContinuousOn w (closedUnitBall 1)) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    TendstoUniformlyOn (fun j x => expSum (m j) (q j x))
      (fun x => Real.exp (w x)) atTop (closedUnitBall 1) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E 1) 1).exists_bound_of_continuousOn hw
  have hmem (x : E 1) (hx : x ∈ closedUnitBall 1) : w x ∈ closedBall (0:ℝ) (M+1) :=
    mem_closedBall_zero_iff.mpr ((hM x hx).trans (le_add_of_nonneg_right zero_le_one))
  have hc := (isCompact_closedBall (0:ℝ) (M+1)).uniformContinuousOn_of_continuous
    Real.continuous_exp.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc _ (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (lt_min one_pos hδ),
    hm.eventually (Metric.tendstoUniformlyOn_iff.mp (expSum_uniform (M+1)) _ (half_pos hε))]
    with j hj hseries
  intro x hx
  have hdist := lt_min_iff.mp (hj x hx)
  have hmem' : q j x ∈ closedBall (0:ℝ) (M+1) := by
    have h := dist_triangle (q j x) (w x) (0:ℝ)
    rw [dist_zero_right,dist_zero_right,dist_comm (q j x)] at h
    exact mem_closedBall_zero_iff.mpr (by linarith only [h,hM x hx,hdist.1])
  exact (dist_triangle _ (Real.exp (q j x)) _).trans_lt
    ((add_lt_add (hd _ (hmem x hx) _ hmem' hdist.2) (hseries _ hmem')).trans_eq
      (add_halves ε))

private theorem disc_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q : ℕ → E 1 → ℝ} {w : E 1 → ℝ} {p : ℕ → E 1 → Y} {v : E 1 → Y}
    (hq : TendstoUniformlyOn q w atTop (closedUnitBall 1))
    (hp : TendstoUniformlyOn p v atTop (closedUnitBall 1))
    (hw : ContinuousOn w (closedUnitBall 1)) (hv : ContinuousOn v (closedUnitBall 1)) :
    TendstoUniformlyOn (fun j x => q j x • p j x) (fun x => w x • v x) atTop
      (closedUnitBall 1) :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall _ _)).mp
    (hq.tendstoLocallyUniformlyOn.smul₀ hp.tendstoLocallyUniformlyOn hw hv)

private theorem disc_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℕ → E 1 → Y} {v : E 1 → Y} (c : ℝ)
    (hp : TendstoUniformlyOn p v atTop (closedUnitBall 1))
    (hv : ContinuousOn v (closedUnitBall 1)) :
    TendstoUniformlyOn (fun j x => c • p j x) (fun x => c • v x) atTop (closedUnitBall 1) :=
  disc_smul ((tendsto_const_nhds (x := c)).tendstoUniformlyOn_const _) hp continuousOn_const hv

private theorem disc_exp_polynomial (p : Poly) (m : ℕ) (c γ : ℝ) :
    ∃ q : Poly, ∀ x, evaluate q x = c * expSum m (-γ * evaluate p x) := by
  let a := MvPolynomial.C (-γ) * p
  refine ⟨MvPolynomial.C c *
    (∑ k ∈ Finset.range m, a^k * MvPolynomial.C (k.factorial : ℝ)⁻¹), ?_⟩
  intro x
  simp [evaluate, a, expSum, div_eq_mul_inv, map_sum]

/-- Polynomial Poisson solves with uniform convergence of the exponential
density and its full first derivative on the closed disc. -/
theorem disc_exp_approx {w : E 1 → ℝ} (hw : ContDiffOn ℝ 1 w (closedUnitBall 1))
    {p : ℕ → Poly}
    (hu : TendstoUniformlyOn (fun j => evaluate (p j)) w atTop (closedUnitBall 1))
    (hd : TendstoUniformlyOn (fun j => fderiv ℝ (evaluate (p j)))
      (fderivWithin ℝ w (closedUnitBall 1)) atTop (closedUnitBall 1))
    (c γ : ℝ) :
    ∃ u : ℕ → E 1 → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j x, x ∈ unitSphere 1 → u j x = 0) ∧
      TendstoUniformlyOn (fun j => Δ (u j)) (fun x => c*Real.exp (-γ*w x)) atTop
        (closedUnitBall 1) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (Δ (u j)))
        (fderivWithin ℝ (fun x => c*Real.exp (-γ*w x)) (closedUnitBall 1)) atTop
        (closedUnitBall 1) := by
  choose q hq using fun j => disc_exp_polynomial (p j) (j+1) c γ
  choose r hr0 hr using fun j => exists_polynomial_zeroDirichlet (q j)
  have hΔ (j : ℕ) : Δ (evaluate (r j)) = fun x => c * expSum (j+1) (-γ * evaluate (p j) x) :=
    funext fun x => (hr j x).trans (hq j x)
  have hK : UniqueDiffOn ℝ (closedUnitBall 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E 1) 1)
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem (mem_ball_self one_pos))⟩
  have hc : ContinuousOn (fun x => -γ * w x) (closedUnitBall 1) :=
    continuousOn_const.mul hw.continuousOn
  have hce := Real.continuous_exp.comp_continuousOn hc
  have hq' : TendstoUniformlyOn (fun j x => -γ * evaluate (p j) x)
      (fun x => -γ * w x) atTop (closedUnitBall 1) := disc_const (-γ) hu hw.continuousOn
  refine ⟨fun j => evaluate (r j),fun j => contDiff_evaluate _,hr0,?_,?_⟩
  · have hm : Tendsto (fun j : ℕ => j+1) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
    have hlim := disc_const c (expSum_moving hq' hc hm) hce
    exact hlim.congr (Eventually.of_forall fun j _ _ => congrFun (hΔ j).symm _)
  · have hdc := hw.continuousOn_fderivWithin hK le_rfl
    have hdc' := (continuousOn_const (c := -γ)).smul hdc
    have hlim := disc_smul (expSum_moving hq' hc tendsto_id) (disc_const (-γ) hd hdc)
      hce hdc'
    have hlim' := disc_const c hlim (hce.smul hdc')
    apply TendstoUniformlyOn.congr_right (TendstoUniformlyOn.congr hlim' ?_) ?_
    · refine Eventually.of_forall (fun j => ?_)
      intro x _
      rw [hΔ j]
      have hder := ((contDiff_evaluate (p j)).differentiable (by simp) x).hasFDerivAt.const_mul (-γ)
      exact (((expSum_derivative j _).comp_hasFDerivAt x hder).const_mul c).fderiv.symm
    · intro x hx
      have hder := (hw.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.const_mul (-γ)
      exact ((hder.exp.const_mul c).fderivWithin (hK x hx)).symm

end PDEWeak
