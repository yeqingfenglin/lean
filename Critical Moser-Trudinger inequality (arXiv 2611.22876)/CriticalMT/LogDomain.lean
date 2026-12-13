import CriticalMT.LogEndpoint
import CriticalMT.Translation

/-!
# Logarithmic estimate on a bounded open set

Subextension on a dilated domain preserves the coefficient and costs
only the volume of an enclosing ball.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R : ℝ}
  {v : ComplexModel n → EReal} {u : ComplexModel n → ℝ}

private theorem log_subdomain (hn : 2 ≤ n) (hΩ : Ω ≤ complexUnitBall n) (hu : IsE0 Ω u) :
    (∫⁻ x in (Ω : Set (ComplexModel n)), EReal.exp (-(u x : EReal))) ≤
    ENNReal.ofReal (Real.pi^n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
  have hn₀ : 0 < n := by omega
  obtain ⟨w,hw,hle,_,he⟩ := exists_subextension hn₀ hΩ hu
  let f (z) := (w z : EReal)
  obtain ⟨hfin,hlog⟩ := keBall_log hn hw.isE1
  have hge := exponentialIntegral_ge_one hn₀ hw.isE1 (zero_le_one : (0 : ℝ) ≤ 1)
  have hpos := ENNReal.toReal_pos (zero_lt_one.trans_le hge).ne' hfin.ne
  have hb : meanExp f ≤ ENNReal.ofReal
      (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
    rw [meanExp_eq]
    apply (ENNReal.le_ofReal_iff_toReal_le hfin.ne (Real.exp_pos _).le).mpr
    apply (Real.log_le_iff_le_exp hpos).mp
    rw [energy_eq_boundedEnergy hn₀ hw] at hlog
    exact hlog.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (boundedEnergy_lt_top hu).ne he)
      (by unfold energyCoefficient; positivity)) _)
  refine le_trans ?_ (mul_le_mul_right hb _)
  unfold meanExp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show Real.pi^n / (n.factorial : ℝ) * ((n.factorial : ℝ)/Real.pi^n) = 1 by field_simp,
    ENNReal.ofReal_one,one_mul]
  refine le_trans ?_ (lintegral_mono_set (μ := volume)
    (f := fun z => EReal.exp (-f z)) (show (Ω : Set (ComplexModel n)) ⊆ complexUnitBall n from hΩ))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  apply EReal.exp_monotone
  unfold f
  rw [← EReal.coe_neg,← EReal.coe_neg,EReal.coe_le_coe_iff]
  exact neg_le_neg (hle x hx)

private theorem log_change_variables {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] {s : Set V} (hs : MeasurableSet s)
    (f : V → ℝ≥0∞) (hR : 0 < R) :
    ENNReal.ofReal (R ^ Module.finrank ℝ V) *
      (∫⁻ x in (fun x : V => R • x) ⁻¹' s, f (R • x) ∂μ) =
      ∫⁻ x in s, f x ∂μ := by
  let g := s.indicator f
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit : V ≃ₜ V).toMeasurableEquiv
  have hI : (∫⁻ x, g (R • x) ∂μ) = ∫⁻ y, g y ∂Measure.map (fun x => R • x) μ :=
    (lintegral_map_equiv g e).symm
  have he : (fun x => g (R • x)) =
      ((fun x : V => R • x) ⁻¹' s).indicator (fun x => f (R • x)) := by
    funext x
    by_cases hx : R • x ∈ s
    · exact (indicator_of_mem hx f).trans (indicator_of_mem hx _).symm
    · exact (indicator_of_notMem hx f).trans (indicator_of_notMem hx _).symm
  have hpre : MeasurableSet ((fun x : V => R • x) ⁻¹' s) :=
    hs.preimage (continuous_id.const_smul R).measurable
  rw [Measure.map_addHaar_smul μ hR.ne', abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _)),
    lintegral_smul_measure, smul_eq_mul, he, lintegral_indicator hpre] at hI
  unfold g at hI
  rw [lintegral_indicator hs] at hI
  rw [hI, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one, one_mul]


theorem log_bounded (hn : 2 ≤ n) (hR : 0 < R) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hu : IsE0 Ω u) :
    (∫⁻ x in (Ω : Set (ComplexModel n)), EReal.exp (-(u x : EReal))) ≤
    volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  have h := log_subdomain hn (dilatedDomain_le_unitBall hR (translated_subset a hΩ))
    (isE0_dilate hR (isE0_translate a hu))
  rw [boundedEnergy_dilate hR (isE0_translate a hu),boundedEnergy_translate a hu] at h
  rw [← lintegral_translate a Ω.isOpen.measurableSet,
    ← log_change_variables volume (Ω.isOpen.measurableSet.preimage
      (show Measurable (fun z => a+z) by fun_prop)) _ hR,
    InnerProductSpace.volume_ball_of_dim_even hd, hd, ← ENNReal.ofReal_pow hR.le,mul_assoc]
  exact mul_le_mul_right h _

theorem log_finite_energy (hn : 2 ≤ n) (hR : 0 < R) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hv : IsE1 Ω v) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-v z)) ≤
      volume (ball (0 : ComplexModel n) R) * ENNReal.ofReal (Real.exp
        (energyCoefficient n * (∫⁻ z, (-v z).toENNReal ∂domainMA hv).toReal + harmonicConstant n)) := by
  have hn₀ : 0 < n := by omega
  obtain ⟨p⟩ := hv.2
  rw [← domainEnergy_eq_integral hn₀ (origin_bound a hΩ) hv,
    domainEnergy_eq_iSup hn₀ (origin_bound a hΩ) p]
  let F (j : ℕ) (z) := EReal.exp (-(p.term j z : EReal))
  have hf (j : ℕ) : AEMeasurable (F j) (volume.restrict (Ω : Set (ComplexModel n))) := by
    apply aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    have hm : Measurable (fun z : Ω => (p.term j z : EReal)) :=
      (upperSemicontinuousOn_iff_restrict.mpr (p.term_mem j).psh.upperSemicontinuousOn).measurable
    exact ENNReal.continuous_exp.measurable.comp hm.neg
  have ht : Tendsto (fun j => ∫⁻ z in (Ω : Set (ComplexModel n)), F j z) atTop
      (𝓝 (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-v z))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone hf
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      intro i j hij
      apply EReal.exp_monotone
      rw [← EReal.coe_neg,← EReal.coe_neg,EReal.coe_le_coe_iff]
      exact neg_le_neg (p.antitone x hx hij)
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (ENNReal.continuous_exp.tendsto _).comp (p.pointwise x hx).neg
  apply le_of_tendsto' ht
  intro j
  refine (log_bounded hn hR hΩ (p.term_mem j)).trans ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono p.energyBound.ne (le_iSup (fun i => boundedEnergy (p.term_mem i)) j))
    (by unfold energyCoefficient; positivity)) _

end CriticalMT
