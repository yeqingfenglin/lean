import PDEWeak.FixedDamping
import PDEWeak.FixedABP
import PDEWeak.SeedBounds
import PDEWeak.SeedApproximation

/-! # Unconditional closed C² estimates for continuous Gibbs fixed points -/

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

/-- Mollify at a scale proportional to ε^(2n). The gradient squared and
the full Hessian of the smooth Dirichlet solve then cost at most a
constant times ε^(-4n). -/
theorem FixedDatum.seeds (hn : 2 ≤ n) (hw : FixedDatum γ w)
    (W : ℝ) (hW : 1 ≤ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ApproxControl w W ε (D / ε^(2*n*2)) := by
  have hn0 : 0 < n := by omega
  have hZ := normalizingIntegral_pos_of_continuousOn hn0 hw.cont.continuousOn γ
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
    hw.cont.continuousOn
  have hbw (x : E n) (hx : x ∈ closedUnitBall n) : |w x| ≤ |B|+1 :=
    (Real.norm_eq_abs _).symm.le.trans ((hb x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨M,hM,hm⟩ := seed_approximation
    (hw.cont.comp (complexCoordinates n).symm.continuous) hw.psh
  obtain ⟨A,hA,ha⟩ := hw.seed_error hn (by positivity : 0 < |B|+1) hM hbw
  obtain ⟨C,hC,hc⟩ := seed_bounds hn0 hw.pos hZ hM
  let D := (C^2+C)*(A+1)^2
  refine ⟨D,by unfold D; positivity,?_⟩
  intro ε he he'
  let δ := ε^(2*n)/(A+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := (div_le_self (by positivity) (le_add_of_nonneg_left hA.le)).trans
    (pow_le_one₀ he.le he')
  obtain ⟨r,hr,h0,h1,h2,_,hi⟩ := hm δ hd hd'
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at hi
  obtain ⟨v,hv,heq⟩ := solve_frozen hn hZ γ hr
  have hvw := ha δ hd hd' r v hr hv heq h0 hi
  obtain ⟨hg,hh⟩ := hc δ hd hd' r v hr hv heq h0 h1 h2
  have hD : (C^2+C)/δ^2 = D/ε^(2*n*2) := by
    unfold D δ
    rw [pow_mul ε (2*n) 2,div_pow,div_div_eq_mul_div]
  refine ⟨v,⟨hv,⟨C/δ,by positivity,?_,hg⟩,?_⟩,?_⟩
  · rw [div_pow,← hD]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hC.le) (by positivity)
  · intro x hx
    rw [← hD]
    exact (hh x hx).trans ((div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg C)) (sq_nonneg δ)).trans
      (le_mul_of_one_le_left (by positivity) hW))
  · intro x hx
    apply le_of_pow_le_pow_left₀ (by omega : 2*n ≠ 0) he.le
    exact (hvw x hx).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : A+1 ≠ 0)))

theorem FixedDatum.closed_two (hn : 2 ≤ n) (hw : FixedDatum γ w) :
    ContDiffOn ℝ 2 w (closedUnitBall n) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall n, HasDirichletHolderAt 2 α w x :=
  hw.two_of_seeds hn (hw.seeds hn)

end PDEWeak
