import CriticalMT.DiscDeficit

/-!
# Sharp logarithmic energy coefficient in every dimension

The upper estimate on the disc uses the power-exponential endpoint.
Its finite additive constant is larger than the lower bound one.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT
variable {v : ComplexModel 1 → EReal}

private theorem disc_young {e : ℝ≥0∞} (he : 0 < e) (hf : e < ⊤) {x : ℝ} (hx : x ≤ 0) :
    EReal.exp (-(x : EReal)) ≤
    ENNReal.ofReal (Real.exp (e.toReal / 4)) * paperWeight 1 e (x : EReal) := by
  have hp := ENNReal.toReal_pos he.ne' hf.ne
  have heq : paperAlpha 1 / paperNorm 1 e ^ ((((1 : ℕ):ℝ) + 1) / ((1:ℕ):ℝ)) = 1/e.toReal := by
    rw [paperNorm_rpow (by decide : 0 < 1)]
    norm_num [paperAlpha]
    field_simp
  rw [paperWeight,heq,domainWeight_coe 1 _ hx,← EReal.coe_neg,EReal.exp_coe,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [show ((((1:ℕ):ℝ) + 1) / ((1:ℕ):ℝ)) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]
  field_simp
  nlinarith [sq_nonneg (e.toReal + 2*x)]

private theorem disc_log_bound_aux (hv : IsE1 (complexUnitBall 1) v)
    {e : ℝ≥0∞} (he : 0 < e) (hf : e < ⊤) (hle : energy hv ≤ e) :
    meanExp v ≤ ENNReal.ofReal (Real.exp (e.toReal / 4 + (1 + Real.log (criticalConstant 1)))) := by
  obtain ⟨p⟩ := hv.2
  have hn : 0 < (1:ℕ) := by decide
  have hΩ : (complexUnitBall 1 : Set (ComplexModel 1)) ⊆ ball 0 1 := Subset.rfl
  rw [energy_eq_iSup hn hv p] at hle
  have h := critical_domain_E1_normalized hn zero_lt_one hΩ p he hf (iSup_le_iff.mp hle)
  have hvol : volume (ball (0 : ComplexModel 1) 1) = ENNReal.ofReal Real.pi := by
    have hd : Module.finrank ℝ (ComplexModel 1) = 2 * 1 :=
      (complexCoordinates 1).toLinearEquiv.finrank_eq.symm.trans (finrank_E 1)
    let : Nontrivial (ComplexModel 1) := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [hd]; omega)
    rw [InnerProductSpace.volume_ball_of_dim_even hd]
    simp
  have hmain : (∫⁻ z in (complexUnitBall 1 : Set (ComplexModel 1)), EReal.exp (-v z)) ≤
      ENNReal.ofReal (Real.exp (e.toReal / 4)) *
        (volume (ball (0 : ComplexModel 1) 1) *
          ENNReal.ofReal (criticalConstant 1 * Real.exp (harmonicConstant 1))) := by
    refine le_trans ?_ (mul_le_mul_right h _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (complexUnitBall 1).isOpen.measurableSet,
      E1_ae_ne_bot hn zero_lt_one hΩ hv] with z hz hb
    have hcoe := EReal.coe_toReal (hv.1 z hz).ne_top hb
    have hx : (v z).toReal ≤ 0 := by
      rw [← EReal.coe_le_coe_iff,hcoe]
      exact (p.le_term 0 z hz).trans (EReal.coe_le_coe_iff.mpr
        (nonpositive_bounded hn hΩ (p.term_mem 0) z hz))
    simpa only [hcoe] using disc_young he hf hx
  unfold meanExp
  refine (mul_le_mul_right hmain _).trans_eq ?_
  have hC : 0 < criticalConstant 1 := endpointConstant_pos _
  rw [hvol,Real.exp_add,Real.exp_add,Real.exp_log hC,show harmonicConstant 1 = 1 by simp [harmonicConstant],
    ← ENNReal.ofReal_mul Real.pi_pos.le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num
  field_simp

theorem disc_log_bound (hv : IsE1 (complexUnitBall 1) v) :
    meanExp v < ⊤ ∧ Real.log (meanExp v).toReal ≤
      logCoefficient 1 * paperEnergy hv + (1 + Real.log (criticalConstant 1)) := by
  have hn : 0 < (1:ℕ) := by decide
  have hf := energy_lt_top hn hv
  have hm (δ : ℝ) (hδ : 0 < δ) := disc_log_bound_aux hv
    (show 0 < energy hv + ENNReal.ofReal δ from
      (ENNReal.ofReal_pos.mpr hδ).trans_le le_add_self)
    (ENNReal.add_lt_top.mpr ⟨hf,ENNReal.ofReal_lt_top⟩) le_self_add
  have hfin := (hm 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin,?_⟩
  have hpos : 0 < (meanExp v).toReal := by
    rw [meanExp_eq] at hfin ⊢
    exact ENNReal.toReal_pos (zero_lt_one.trans_le (exponentialIntegral_ge_one hn hv zero_le_one)).ne'
      hfin.ne
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hu := (Real.log_le_iff_le_exp hpos).mpr ((ENNReal.le_ofReal_iff_toReal_le hfin.ne
    (Real.exp_pos _).le).mp (hm δ hδ))
  rw [ENNReal.toReal_add hf.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hu
  rw [log_energy_eq]
  norm_num [energyCoefficient]
  linarith

theorem disc_coefficient_iff (A : ℝ) :
    (∃ C : ℝ, ∀ (u : ComplexModel 1 → EReal) (hu : IsE1 (complexUnitBall 1) u),
      Real.log (meanExp u).toReal ≤ A * paperEnergy hu + C) ↔
      logCoefficient 1 ≤ A := by
  constructor
  · rintro ⟨C,h⟩
    by_contra! ha
    let a := max A 0
    let k := logCoefficient 1
    have hk : 0 < k := by unfold k logCoefficient; positivity
    have hak : a < k := max_lt ha hk
    have ha₀ : 0 ≤ a := le_max_right _ _
    obtain ⟨L,hL⟩ := exists_gt (max 0 (k*C/(k-a)))
    obtain ⟨hl,hl'⟩ := max_lt_iff.mp hL
    rw [div_lt_iff₀ (sub_pos.mpr hak)] at hl'
    let b := Real.exp L - 1
    have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)
    obtain ⟨u,hu,hI,he⟩ := disc_deficit b hb
    have h' : Real.log (meanExp u).toReal ≤ a * paperEnergy hu + C :=
      (h u hu).trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by unfold paperEnergy; positivity)) _)
    have hlog : Real.log (meanExp u).toReal = L := by
      rw [hI,ENNReal.toReal_ofReal (by positivity),show 1+b = Real.exp L by unfold b; ring,Real.log_exp]
    rw [hlog] at he h'
    change L - k * paperEnergy hu = _ at he
    have hpos : 0 < b/(1+b) := by positivity
    linarith only [hl',mul_le_mul_of_nonneg_left h' hk.le,
      mul_nonneg ha₀ (show 0 ≤ L - k * paperEnergy hu from hpos.le.trans_eq he.symm)]
  · intro h
    refine ⟨1 + Real.log (criticalConstant 1),fun u hu => (disc_log_bound hu).2.trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_right h (by unfold paperEnergy; positivity)) _

theorem sharp_log_coefficient {n : ℕ} (hn : 0 < n) (A : ℝ) :
    (∃ C : ℝ, ∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      Real.log (meanExp u).toReal ≤ A * paperEnergy hu + C) ↔
      logCoefficient n ≤ A := by
  by_cases h : n = 1
  · subst n
    exact disc_coefficient_iff A
  exact log_coefficient_iff (by omega) A

end CriticalMT
