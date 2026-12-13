import CriticalMT.SpikeGluing
import CriticalMT.PowerSharp

/-!
# Sharpness on every fixed domain admitting one smooth nonzero test
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh smoothDensity)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R r b : ℝ} {a : ComplexModel n}

variable {ψ u : ComplexModel n → ℝ}

theorem inserted_energy (hn : 0 < n) (hr : 0 < r) (hb : 0 < b)
    (hu : IsE0 Ω u) (hB : ball a r ⊆ (Ω : Set (ComplexModel n)))
    {K : ℝ} (hK : 2 ≤ K) (hin : EqOn u (fun x => spike a r b x + -K) (ball a r))
    (hout : ∀ x ∉ ball a r, -u x ≤ K+2) :
    (boundedEnergy hu).toReal ≤
      (((n:ℝ)+1) * Real.log (1+b) + K) * ((n:ℝ)+1)^n +
      (K+2) * (topMeasure hu.locallyBoundedPsh univ).toReal := by
  let μ := topMeasure hu.locallyBoundedPsh
  let Q := ((n:ℝ)+1) * Real.log (1+b) + K
  have hk : 0 < K := by linarith
  have hlog : 0 ≤ Real.log (1+b) := Real.log_nonneg (by linarith)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hlow (x) (hx : x ∈ ball a r) : -u x ≤ Q := by
    rw [hin hx]
    dsimp only
    rw [spike_apply, Real.log_div (by positivity) (by positivity)]
    unfold Q
    have he := Real.log_nonneg
      (show 1 ≤ 1 + b * ‖r⁻¹ • (-a + x)‖ ^ 2 from le_add_of_nonneg_right (by positivity))
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) he]
  have hm : μ (ball a r) ≤ ENNReal.ofReal (((n:ℝ)+1)^n) := by
    let V := ballDomain a r
    have hV : V ≤ Ω := hB
    let hq := isLocallyBoundedPshOn_of_isSmoothPshOn (spike_psh hb a r V)
    change topMeasure hu.locallyBoundedPsh (V : Set (ComplexModel n)) ≤ _
    rw [← Measure.restrict_apply_univ, topMeasure_restrict hu.locallyBoundedPsh hV,
      topMeasure_congr _ (locallyBoundedPsh_add_const hq (-K)) hin, topMeasure_add_const hq]
    exact spike_mass hn hr hb a
  have hmain : boundedEnergy hu ≤ ENNReal.ofReal Q * ENNReal.ofReal (((n:ℝ)+1)^n)
      + ENNReal.ofReal (K+2) * μ univ := by
    change (∫⁻ x, ENNReal.ofReal (-u x) ∂μ) ≤ _
    rw [← lintegral_add_compl _ (measurableSet_ball : MeasurableSet (ball a r))]
    apply add_le_add
    · refine le_trans (b := ∫⁻ _x in ball a r, ENNReal.ofReal Q ∂μ) ?_ ?_
      · apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact ENNReal.ofReal_le_ofReal (hlow x hx)
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_right hm _
    · refine le_trans (b := ∫⁻ _x in (ball a r)ᶜ, ENNReal.ofReal (K+2) ∂μ) ?_ ?_
      · apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
        exact ENNReal.ofReal_le_ofReal (hout x hx)
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_right (measure_mono (subset_univ _)) _
  have hμ : μ univ ≠ ⊤ := hu.finiteMass.ne
  have hfin : ENNReal.ofReal (K+2) * μ univ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,hfin⟩) hmain
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- A lower bound for the linear exponential on the inner ball. -/
theorem inserted_exp (hn : 0 < n) (hr : 0 < r) (hb : 0 < b)
    (hu : IsE0 Ω u) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (hB : ball a r ⊆ (Ω : Set (ComplexModel n)))
    {K : ℝ} (hK : 2 ≤ K) (hin : EqOn u (fun x => spike a r b x + -K) (ball a r)) :
    (r^(2*n) * (Real.pi^n / (n.factorial : ℝ))) * (1 + b) ≤
      (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-(u z : EReal))).toReal := by
  let F := fun z => EReal.exp (-(u z : EReal))
  have hF (z) : F z = ENNReal.ofReal (Real.exp (-u z)) := by
    unfold F
    rw [← EReal.coe_neg, EReal.exp_coe]
  have hf : (∫⁻ z in (Ω : Set (ComplexModel n)), F z) < ⊤ := by
    obtain ⟨C,hC⟩ := hu.bounded
    refine lt_of_le_of_lt (b := ∫⁻ _z in (Ω : Set (ComplexModel n)), ENNReal.ofReal (Real.exp C)) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      rw [hF]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hC z hz)))
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hΩ).trans_lt measure_ball_lt_top)
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  rw [← spike_exp hn hr hb a]
  refine le_trans ?_ (lintegral_mono_set (μ := volume) (f := F) hB)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [hF, hin hx]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Failure of every smaller logarithmic coefficient on the given domain.
The additive constant can depend arbitrarily on the domain. -/
theorem domain_log_sharp (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : TestDomain Ω ψ W) {c : ℝ} (hc : 0 ≤ c) (hc' : c < energyCoefficient n) (M : ℝ) :
    ∃ (v : ComplexModel n → ℝ) (hv : TestDomain Ω v W),
      let Z := (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-(v z : EReal))).toReal
      0 < Z ∧ c * (boundedEnergy (hv.mem hΩ)).toReal + M < Real.log Z := by
  obtain ⟨a,r,K,w,hr,hK,hw,hB,hlow,hshift⟩ := h.collar hn hΩ
  have hBr : ball a r ⊆ (Ω : Set (ComplexModel n)) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r ≤ 2*r))).trans hB
  let A := r^(2*n) * (Real.pi^n / (n.factorial : ℝ))
  have hA : 0 < A := by unfold A; positivity
  let D := K * ((n:ℝ)+1)^n + (K+2) * (topMeasure (hw.mem hΩ).locallyBoundedPsh univ).toReal
  have hgap : 0 < 1 - c * ((n:ℝ)+1)^(n+1) := by
    unfold energyCoefficient at hc'
    rw [← one_div, lt_div_iff₀ (by positivity)] at hc'
    exact sub_pos.mpr hc'
  obtain ⟨L, hL⟩ := exists_gt (max 0 ((c*D + M - Real.log A)/(1 - c*((n:ℝ)+1)^(n+1))))
  obtain ⟨hL0, hLc⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀ hgap] at hLc
  let b := Real.exp L - 1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL0)
  have heq : Real.log (1+b) = L := by rw [show 1+b = Real.exp L by unfold b; ring, Real.log_exp]
  obtain ⟨v,hv,hin,hout,hm⟩ := insert_spike hΩ hw hr hK hB hlow hb (hshift b hb)
  have he := inserted_energy hn hr hb (hv.mem hΩ) hBr hK hin hout
  rw [hm, heq] at he
  have hZ := inserted_exp hn hr hb (hv.mem hΩ) hΩ hBr hK hin
  have hpos : 0 < A * (1+b) := by positivity
  refine ⟨v,hv,hpos.trans_le hZ,lt_of_lt_of_le ?_ (Real.log_le_log hpos hZ)⟩
  rw [Real.log_mul hA.ne' (by positivity), heq]
  rw [pow_succ] at hLc
  unfold D at hLc
  linarith only [hLc,mul_le_mul_of_nonneg_left he hc]

/-- The critical coefficient is optimal even on this one fixed domain. -/
theorem domain_coefficient_sharp (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : TestDomain Ω ψ W) {A : ℝ} (hA : paperAlpha n < A) (M : ℝ) :
    ∃ (u : ComplexModel n → ℝ) (hu : TestDomain Ω u W),
      ENNReal.ofReal M < ∫⁻ z in (Ω : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp (A * |u z / paperNorm n (boundedEnergy (hu.mem hΩ))| ^
          (((n:ℝ)+1)/n))) := by
  obtain ⟨a, ha, hcoef⟩ := sharp_parameter hn hA
  have ha0 : 0 < a := lt_trans (by positivity : 0 < (n:ℝ)) ha
  have hd : dualCoefficient n a < energyCoefficient n := dualCoefficient_lt hn ha
  obtain ⟨v,hv,hpos,hlog⟩ := domain_log_sharp hn hΩ h
    (by unfold dualCoefficient; positivity) hd (dualCoefficient n a + Real.log (max 1 M))
  let μ : Measure (ComplexModel n) := volume.restrict (Ω : Set (ComplexModel n))
  have hnp : ∀ᵐ z ∂μ, (v z : EReal) ≤ 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact_mod_cast nonpositive_bounded hn hΩ (hv.mem hΩ) z hz
  obtain ⟨c,hc,he,hlarge⟩ := sharp_reduction hn ha0 μ (fun z => (v z : EReal))
    hnp (boundedEnergy_lt_top (hv.mem hΩ)) M hpos hlog
  let hu := hv.scale hc
  have hunit : boundedEnergy (hu.mem hΩ) ≤ 1 := (boundedEnergy_const_mul (hv.mem hΩ) hc).trans_le he
  have hpos' := energy_pos_of_nonzero hn hΩ (hu.mem hΩ) hu.nonzero
  refine ⟨_,hu,hlarge.trans_le ?_⟩
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  have hneg : c * v z ≤ 0 := nonpositive_bounded hn hΩ (hu.mem hΩ) z hz
  have hq : 0 < ((n:ℝ)+1)/n := by positivity
  have hp := neg_nonneg.mpr hneg
  have ht := Real.rpow_nonneg hp (((n:ℝ)+1)/n)
  rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_rpow_of_nonneg hp hq.le,
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast ht),
    ← EReal.coe_mul, EReal.exp_coe, ← abs_of_nonpos hneg]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hcoef _ hpos' hunit _))

/-- For any positive coefficient, every strictly larger power fails. -/
theorem domain_power_sharp (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : TestDomain Ω ψ W) {r a : ℝ} (hr : ((n : ℝ) + 1) / n < r)
    (ha : 0 < a) (M : ℝ) :
    ∃ (u : ComplexModel n → ℝ) (hu : TestDomain Ω u W),
      ENNReal.ofReal M < ∫⁻ z in (Ω : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp (a * |u z / paperNorm n (boundedEnergy (hu.mem hΩ))| ^ r)) := by
  let p := ((n : ℝ) + 1) / n
  let A := paperAlpha n + 1
  have hp : 0 < p := by unfold p; positivity
  have hA : 0 < A := by unfold A paperAlpha; positivity
  let K := A * ((A / a) ^ (r-p)⁻¹) ^ p
  obtain ⟨u, hu, hlarge⟩ := domain_coefficient_sharp hn hΩ h
    (show paperAlpha n < A from lt_add_of_pos_right _ zero_lt_one) (Real.exp K * M)
  let v (z) := u z / paperNorm n (boundedEnergy (hu.mem hΩ))
  refine ⟨u, hu, ?_⟩
  by_contra! h
  apply hlarge.not_ge
  calc
    _ ≤ ∫⁻ z in (Ω : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (a * |v z| ^ r)) ∂volume := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (power_exponent_le hp hr hA ha (v z)))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right h _

end CriticalMT
