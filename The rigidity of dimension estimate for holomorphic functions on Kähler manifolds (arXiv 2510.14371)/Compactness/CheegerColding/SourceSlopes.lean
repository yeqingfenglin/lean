import CheegerColding.SlopeTransfer
import CheegerColding.MovingVolume
import CheegerColding.BishopGromov

/-!
# Transfer of a strict lower bound for the relative size of the exceptional set
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {ε q c : ℝ} {R r : ℝ} {a b d : Y}

theorem MeasuredLimit.eventually_violations
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hR : 0 < R) (hr : 0 < r) (he : 0 < ε) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (h : ENNReal.ofReal q * μ (ball z R) < μ (slopeBad z R r ε 0 (poleRelation a b d c))) :
    ∀ᶠ i in atTop, ENNReal.ofReal q * (M i).volume (ball (L.sample i z) R) <
      (M i).volume (slopeBad (L.sample i z) R r ε 0
        (poleRelation (L.sample i a) (L.sample i b) (L.sample i d) c)) := by
  let _ := H.regular
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  let ν := fun i => w i • (M i).volume
  let _ : ∀ i, IsFiniteMeasureOnCompacts (ν i) := by
    intro i
    constructor
    intro A hA
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hw i).lt_top hA.measure_lt_top
  obtain ⟨C,hC,hC'⟩ := exists_between h
  have ht := H.ball_volume_tendsto (continuous_modelVolume (m+1) (K^2))
    (fun _ hr => modelVolume_pos (by omega) (sq_nonneg K) hr)
    (Eventually.of_forall fun i => ((M i).bishop_gromov (hk i)).smul (w i))
    z (fun i => L.sample i z) (by simp) hR _ tendsto_const_nhds
  have hl : Tendsto (fun i => ν i (ball (L.sample i z) R)) atTop (𝓝 (μ (ball z R))) := by
    have hl' : Tendsto (fun i => (ν i).real (ball (L.sample i z) R)) atTop
        (𝓝 (μ.real (ball z R))) := ht.1
    simpa only [Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using
      ENNReal.tendsto_ofReal hl'
  have hu := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal q) hl (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hu.eventually (gt_mem_nhds hC),H.lower_slopeBad hR hr he hc hc' hC']
    with i hi hi'
  have hh := lt_trans hi hi'
  unfold ν at hh
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] at hh
  exact lt_of_not_ge fun hle => hh.not_ge (mul_le_mul_right hle _)

end CheegerColding
