import PDEWeak.FixedComparison
import PDEWeak.StepData

/-! # Propagation of the uniform error in one inverse iteration -/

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

private theorem log_mass_le (hn : 0 < n) (hγ : 0 < γ) {ε : ℝ}
    (hq : Continuous q) (hw : Continuous w)
    (hd : ∀ x ∈ closedUnitBall n, w x - q x ≤ ε) :
    Real.log (normalizingIntegral γ q) ≤ γ * ε + Real.log (normalizingIntegral γ w) := by
  have hi {p : E n → ℝ} (hp : Continuous p) :
      IntegrableOn (fun x => Real.exp (-γ * p x)) (unitBall n) (volume0 n) :=
    (Real.continuous_exp.comp (continuous_const.mul hp)).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall
      (by rw [volume0_unitBall n hn]; exact ENNReal.one_ne_top)
  rw [← Real.exp_le_exp,Real.exp_log (normalizingIntegral_pos_of_continuousOn hn
    hq.continuousOn γ),Real.exp_add,
    Real.exp_log (normalizingIntegral_pos_of_continuousOn hn hw.continuousOn γ)]
  unfold normalizingIntegral
  rw [← integral_const_mul]
  apply integral_mono_ae (hi hq) ((hi hw).const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume0 n)
    (show MeasurableSet (unitBall n) from measurableSet_ball)] with x hx
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hd _ (ball_subset_closedBall hx)) hγ.le]

/-- The Gibbs operator can expand the uniform error by at most a fixed factor
in a neighborhood of the weak solution. -/
theorem FixedDatum.next (hn : 2 ≤ n) (hw : FixedDatum γ w)
    {B ε : ℝ} (hb : ∀ x ∈ closedUnitBall n, |w x| ≤ B)
    (he : 0 < ε) (he' : ε ≤ 1) (he'' : (2*γ+1)*ε ≤ 1)
    (hq : SmoothBall q) (hd : ∀ x ∈ closedUnitBall n, |q x - w x| ≤ ε) :
    ∃ v : E n → ℝ, SmoothBall v ∧ GibbsStep γ (B+1) q v ∧
      ∀ x ∈ closedUnitBall n, |v x - w x| ≤ (2*B*(2*γ+1))*ε := by
  have hn0 : 0 < n := by omega
  have hγ := hw.pos
  obtain ⟨v,hs,hz,hp,hEq⟩ := smoothGibbsDirichletSolvable_unconditional hn γ
    q hq.smooth hq.zero hq.pos
  have hv : SmoothBall v := ⟨hs,hz,hp⟩
  have hqB (x : E n) (hx : x ∈ closedUnitBall n) : -(B+1) ≤ q x ∧ q x ≤ 0 :=
    ⟨by linarith only [(abs_le.mp (hd x hx)).1,(abs_le.mp (hb x hx)).1,he'],
      hq.nonpos hn0 _ hx⟩
  refine ⟨v,hv,⟨hq.smooth,hs,hq.zero,hz,fun x hx => (hq.pos x hx).posSemidef,hp,hEq,hqB⟩,?_⟩
  have hl := log_mass_le hn0 hγ hq.smooth.continuous hw.cont (ε := ε)
    (fun x hx => by linarith only [(abs_le.mp (hd x hx)).1])
  have hr := log_mass_le hn0 hγ hw.cont hq.smooth.continuous (ε := ε)
    (fun x hx => (abs_le.mp (hd x hx)).2)
  have hpos {p : E n → ℝ} (hc : Continuous p) (x : E n) :
      0 < gibbsDensity γ p x := div_pos (Real.exp_pos _)
    (normalizingIntegral_pos_of_continuousOn hn0 hc.continuousOn γ)
  intro x hx
  rw [mul_assoc]
  apply hw.compare hn0 hv hb (by positivity) he'' _ x hx
  intro y hy
  have h := abs_le.mp (hd y (ball_subset_closedBall hy))
  have h1 := mul_le_mul_of_nonneg_left h.1 hγ.le
  have h2 := mul_le_mul_of_nonneg_left h.2 hγ.le
  have hpw := hpos hw.cont y
  have hpq := hpos hq.smooth.continuous y
  rw [hEq y hy,← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) hpw) hpq,
    ← Real.log_lt_log_iff hpq (mul_pos (Real.exp_pos _) hpw),
    Real.log_mul (Real.exp_ne_zero _) hpw.ne',Real.log_mul (Real.exp_ne_zero _) hpw.ne',
    Real.log_exp,Real.log_exp, log_gibbsDensity_eq hn0 γ hw.cont.continuousOn,
    log_gibbsDensity_eq hn0 γ hq.smooth.continuous.continuousOn]
  constructor <;> linarith only [h1,h2,hl,hr,he]

end PDEWeak
