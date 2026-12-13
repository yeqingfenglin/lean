import PDEWeak.FixedComparison
import PDEWeak.DiscGradient
import KEBall.MoserTrudingerDisc

/-! # Polynomial Poisson approximations on the disc

The determinant in complex dimension one is one quarter of the real
Laplacian. The matrix calculation below follows KEBall.MoserTrudingerDisc.
Uniform approximation of the source suffices for convergence to the
particular weak potential. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

open scoped Laplacian
open KEBall.BrezisMerle KEBall.DiscPolynomial
variable {γ : ℝ} {w : E 1 → ℝ}

private theorem disc_pos {u : E 1 → ℝ} {x : E 1}
    (hu : ContDiffAt ℝ ∞ u x) (hΔ : 0 < Δ u x) : (complexHessian u x).PosDef := by
  have hd := complexHessian_det_re_eq_laplacian_div_four hu
  rw [Matrix.det_fin_one] at hd
  have he : complexHessian u x = Matrix.diagonal (fun _ : Fin 1 => ((Δ u x / 4 : ℝ) : ℂ)) := by
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    simp only [Matrix.diagonal_apply_eq]
    apply Complex.ext
    · exact hd
    · rw [complexHessian_real_entry hu]
      rw [realHessian_symm hu (realDirection 0) (imagDirection 0), sub_self]
      norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_im]
  rw [he]
  apply Matrix.PosDef.diagonal
  intro _
  exact_mod_cast (div_pos hΔ (by norm_num) : 0 < Δ u x / 4)

theorem FixedDatum.disc_converges (hw : FixedDatum γ w) {u : ℕ → E 1 → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hz : ∀ j x, x ∈ unitSphere 1 → u j x = 0)
    (hf : TendstoUniformlyOn (fun j => Δ (u j)) (fun x => 4*gibbsDensity γ w x)
      atTop (closedUnitBall 1)) :
    TendstoUniformlyOn u w atTop (closedUnitBall 1) := by
  have hc := isCompact_closedBall (0 : E 1) 1
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hw.cont.continuousOn
  let B := |M|+1
  have hb : 0 < B := by unfold B; positivity
  have hbw (x : E 1) (hx : x ∈ closedUnitBall 1) : |w x| ≤ B :=
    (Real.norm_eq_abs _).symm.le.trans ((hM x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)))
  have hd : Continuous (gibbsDensity γ w) :=
    (Real.continuous_exp.comp (continuous_const.mul hw.cont)).div_const _
  obtain ⟨y,_,hy⟩ := hc.exists_isMinOn ⟨0,mem_closedBall_self (by norm_num)⟩ hd.continuousOn
  have hpos : 0 < gibbsDensity γ w y := div_pos (Real.exp_pos _)
    (normalizingIntegral_pos_of_continuousOn (by decide) hw.cont.continuousOn γ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro d hd'
  let ε := min 1 (d / (4*B))
  have he : 0 < ε := by unfold ε; positivity
  have hl : 0 < 1-Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr : 0 < Real.exp ε-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr he)
  let a := min (1-Real.exp (-ε)) (Real.exp ε-1)
  have ha : 0 < a := lt_min hl hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (a*gibbsDensity γ w y)
    (by positivity)] with j hj x hx
  have hgap (z : E 1) (hz' : z ∈ unitBall 1) :
      Real.exp (-ε)*gibbsDensity γ w z < Δ (u j) z / 4 ∧
      Δ (u j) z / 4 < Real.exp ε*gibbsDensity γ w z := by
    have hzc := ball_subset_closedBall hz'
    have hmin : gibbsDensity γ w y ≤ gibbsDensity γ w z := hy hzc
    have h1 := mul_le_mul (show a ≤ 1-Real.exp (-ε) from min_le_left _ _) hmin hpos.le hl.le
    have h2 := mul_le_mul (show a ≤ Real.exp ε-1 from min_le_right _ _) hmin hpos.le hr.le
    have h := hj z hzc
    rw [Real.dist_eq,abs_lt] at h
    have hh := mul_pos ha hpos
    constructor <;> linarith only [h.1,h.2,h1,h2,hh]
  have hq : SmoothBall (u j) :=
    ⟨hu j,hz j,fun z h => disc_pos (hu j).contDiffAt (by
      have hp := lt_trans (mul_pos (Real.exp_pos _) (hpos.trans_le (hy (ball_subset_closedBall h))))
        (hgap z h).1
      linarith)⟩
  have h := hw.compare (by decide) hq hbw he (min_le_left _ _) (fun z h => by
    rw [complexHessian_det_re_eq_laplacian_div_four (hu j).contDiffAt]
    exact hgap z h) x hx
  have hε : ε*(4*B) ≤ d := (le_div_iff₀ (by positivity : 0 < 4*B)).mp (min_le_right _ _)
  rw [dist_comm,Real.dist_eq]
  linarith only [h,hε,hd']

theorem FixedDatum.disc_polynomials (hw : FixedDatum γ w) :
    ContDiffOn ℝ 1 w (closedUnitBall 1) ∧
    ∃ p : ℕ → MvPolynomial (Fin 2) ℝ,
      TendstoUniformlyOn (fun j => evaluate (p j)) w atTop (closedUnitBall 1) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (evaluate (p j)))
        (fderivWithin ℝ w (closedUnitBall 1)) atTop (closedUnitBall 1) := by
  have hf : Continuous (fun x => 4*gibbsDensity γ w x) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hw.cont)).div_const _)
  choose q hq using fun j : ℕ => exists_polynomial_uniformApprox hf.continuousOn
    (by positivity : (0 : ℝ) < 1 / ((j:ℝ)+1))
  choose p hp hΔ using fun j => exists_polynomial_zeroDirichlet (q j)
  have ht : TendstoUniformlyOn (fun j => Δ (evaluate (p j)))
      (fun x => 4*gibbsDensity γ w x) atTop (closedUnitBall 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro d hd
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
      with j hj x hx
    rw [dist_comm,Real.dist_eq,hΔ]
    exact (hq j x hx).trans hj
  have hs := fun j => contDiff_evaluate (p j)
  have hu := hw.disc_converges hs hp ht
  obtain ⟨hw1,hD⟩ := disc_one hs hp hw.cont.continuousOn hf.continuousOn hu ht
  exact ⟨hw1,p,hu,hD⟩

end PDEWeak
