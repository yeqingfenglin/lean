import PDEWeak.FiniteDamping
import PDEWeak.PairRegularity

/-! # Smooth pairs with bounded derivatives converging to the prescribed fixed point -/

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

def ApproxControl (w : E n → ℝ) (W ε R : ℝ) : Prop :=
  ∃ q : E n → ℝ, BallControl W R q ∧ ∀ x ∈ closedUnitBall n, |q x - w x| ≤ ε

private theorem BallControl.gradient {W R : ℝ} (h : BallControl W R q) :
    ∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ R+1 := by
  obtain ⟨G,_,hg,hg'⟩ := h.grad
  exact fun x hx => (hg' x hx).trans (by nlinarith [sq_nonneg (G-1)])

private theorem uniform_errors {u : ℕ → E n → ℝ} {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ j x, x ∈ closedUnitBall n → |u j x - w x| ≤ ε j) :
    TendstoUniformlyOn u w atTop (closedUnitBall n) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro d hd
  filter_upwards [he.eventually (gt_mem_nhds hd)] with j hj x hx
  rw [dist_comm,Real.dist_eq]
  exact (h j x hx).trans_lt hj

theorem FixedDatum.two_of_seeds (hn : 2 ≤ n) (hw : FixedDatum γ w) {p : ℕ}
    (seed : ∀ W : ℝ, 1 ≤ W → ∃ D : ℝ, 0 < D ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ApproxControl w W ε (D / ε^p)) :
    ContDiffOn ℝ 2 w (closedUnitBall n) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α w x := by
  have hn0 : 0 < n := by omega
  have hγ := hw.pos
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
    hw.cont.continuousOn
  let B := |M|+1
  have hB : 0 < B := by unfold B; positivity
  have hb (x : E n) (hx : x ∈ closedUnitBall n) : |w x| ≤ B :=
    (Real.norm_eq_abs _).symm.le.trans ((hm x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)))
  let K := 2*B*(2*γ+1)+1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hk := zero_lt_one.trans_le hK
  let σ := 1 / (2*K^p)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (by nlinarith [one_le_pow₀ (n := p) hK]) |>.trans (by norm_num)
  obtain ⟨W,C,η,hW,hC,hη,hstep⟩ := control_next hn0 hw (show 0 < B+1 by positivity) hs hs'
  have hw0 := zero_lt_one.trans_le hW
  let r := min η (min 1 (1/(2*γ+1)))
  have hr : 0 < r := by unfold r; positivity
  have h1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have next (e : ℝ) (he : 0 < e) (her : e ≤ r) {R : ℝ} (ha : ApproxControl w W (e/K) R) :
      ∃ q v : E n → ℝ, GibbsStep γ (B+1) q v ∧ BallControl W R q ∧
        BallControl W (C+σ*R) v ∧ (∀ x ∈ closedUnitBall n, |q x-w x| ≤ e) ∧
        ∀ x ∈ closedUnitBall n, |v x-w x| ≤ e := by
    obtain ⟨q,hq,hd⟩ := ha
    have hsmall := div_le_self he.le hK
    have hmul : (2*γ+1)*(e/K) ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 2*γ+1)]
      exact hsmall.trans (her.trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨v,_,step,hv⟩ := hw.next hn hb (by positivity)
      (hsmall.trans (her.trans h1)) hmul hq.data hd
    have hv' (x : E n) (hx : x ∈ closedUnitBall n) : |v x-w x| ≤ e := by
      refine (hv x hx).trans ?_
      calc
        _ ≤ K*(e/K) := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = e := mul_div_cancel₀ e hk.ne'
    exact ⟨q,v,step,hq,hstep q v step (fun x hx => (hv' x hx).trans
      (her.trans (min_le_left _ _))) R hq, fun x hx => (hd x hx).trans hsmall,hv'⟩
  obtain ⟨D,hD,hseed⟩ := seed W hW
  have hfinite := finite_damping (P := ApproxControl w W) (η := r) (p := p)
    hK hD hC (by
      rintro e a b hab ⟨q,hq,hd⟩
      exact ⟨q,hq.mono hw0.le hab,hd⟩)
    (fun e he her => hseed e he (her.trans h1)) (by
      intro e R he her ha
      obtain ⟨_,v,_,_,hv,_,hd⟩ := next e he her ha
      exact ⟨v,hv,hd⟩)
  let ε (j : ℕ) := r * (1 / ((j:ℝ)+1))
  have he (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have he' (j : ℕ) : ε j ≤ r := mul_le_of_le_one_right hr.le
    (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by norm_num))
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  choose q v step hq hv hqu hvu using fun j : ℕ =>
    next (ε j) (he j) (he' j) (hfinite _ (by positivity) ((div_le_self (he j).le hK).trans (he' j)))
  let R := 2*C+1+(C+σ*(2*C+1))
  have hR : 0 < R := by unfold R; positivity
  have hq' (j : ℕ) : BallControl W R (q j) := (hq j).mono hw0.le (le_add_of_nonneg_right (by positivity))
  have hv' (j : ℕ) : BallControl W R (v j) := (hv j).mono hw0.le (le_add_of_nonneg_left (by positivity))
  obtain ⟨a,b,ha,hb',hd⟩ := gibbs_step_density hn0 hγ (B+1)
  obtain ⟨T,hT,htr⟩ := exists_uniform_trace_bound_of_gibbs_density (B := B+1) hn0 hγ.le ha hb'
  have htrace (j : ℕ) := htr (v j) (q j) (step j).hv (step j).hq (step j).hv0
    (step j).hq0 (step j).hvP (step j).hqP (step j).hEq
    (fun x hx => hd _ _ (step j) x (ball_subset_closedBall hx))
    (fun x hx => ((step j).hqB x hx).1) (R+1) (by positivity)
    (fun x hx => (hq' j).gradient x (ball_subset_closedBall hx))
  exact closed_two_of_pairs hn hγ (by positivity) (by positivity) (by positivity)
    (fun j => (step j).hq) (fun j => (step j).hv) (fun j => (step j).hv0)
    (fun j => (step j).hvP) (fun j => (step j).hEq) (fun j => (step j).hqB)
    htrace (fun j => (hq' j).gradient) (fun j => (hv' j).gradient)
    (fun j => (hq' j).hess) (fun j => (hv' j).hess)
    hw.cont.continuousOn (uniform_errors ht hvu) (uniform_errors ht hqu)

end PDEWeak
