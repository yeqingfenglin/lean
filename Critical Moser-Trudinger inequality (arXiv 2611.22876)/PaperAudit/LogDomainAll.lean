import LogReduction
import CriticalMT.Translation
import CriticalMT.DomainSharp

/-!
# Corollary 7.3 in every positive complex dimension

The subextension, change of variables and monotone convergence arguments
are adapted from CriticalMT/LogDomain.lean. Here the logarithmic theorem
on the ball supplies the estimate in dimension one as well.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal ContDiff
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
open CriticalMT
namespace PaperAudit
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R : ℝ}
  {v : ComplexModel n → EReal} {u : ComplexModel n → ℝ}

private theorem log_subdomain_from_ball (h : FullLog) (hn : 0 < n) (hΩ : Ω ≤ complexUnitBall n) (hu : IsE0 Ω u) :
    (∫⁻ x in (Ω : Set (ComplexModel n)), EReal.exp (-(u x : EReal))) ≤
    ENNReal.ofReal (Real.pi^n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
  obtain ⟨w,hw,hle,_,he⟩ := exists_subextension hn hΩ hu
  let f (z) := (w z : EReal)
  obtain ⟨hfin,hlog⟩ := (h n hn).1 _ hw.isE1
  rw [meanExp_eq] at hfin
  rw [meanExp_eq, log_energy_eq] at hlog
  have hge := exponentialIntegral_ge_one hn hw.isE1 (zero_le_one : (0 : ℝ) ≤ 1)
  have hpos := ENNReal.toReal_pos (zero_lt_one.trans_le hge).ne' hfin.ne
  have hb : meanExp f ≤ ENNReal.ofReal
      (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
    rw [meanExp_eq]
    apply (ENNReal.le_ofReal_iff_toReal_le hfin.ne (Real.exp_pos _).le).mpr
    apply (Real.log_le_iff_le_exp hpos).mp
    rw [energy_eq_boundedEnergy hn hw] at hlog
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

private theorem dilation_lintegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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


private theorem log_bounded_from_ball (h : FullLog) (hn : 0 < n) (hR : 0 < R) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hu : IsE0 Ω u) :
    (∫⁻ x in (Ω : Set (ComplexModel n)), EReal.exp (-(u x : EReal))) ≤
    volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (Real.exp (energyCoefficient n * (boundedEnergy hu).toReal + harmonicConstant n)) := by
  have hd : Module.finrank ℝ (ComplexModel n) = 2 * n :=
    (complexCoordinates n).toLinearEquiv.finrank_eq.symm.trans (finrank_E n)
  let : Nontrivial (ComplexModel n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hd]; omega)
  have h := log_subdomain_from_ball h hn (dilatedDomain_le_unitBall hR (translated_subset a hΩ))
    (isE0_dilate hR (isE0_translate a hu))
  rw [boundedEnergy_dilate hR (isE0_translate a hu),boundedEnergy_translate a hu] at h
  rw [← lintegral_translate a Ω.isOpen.measurableSet,
    ← dilation_lintegral volume (Ω.isOpen.measurableSet.preimage
      (show Measurable (fun z => a+z) by fun_prop)) _ hR,
    InnerProductSpace.volume_ball_of_dim_even hd, hd, ← ENNReal.ofReal_pow hR.le,mul_assoc]
  exact mul_le_mul_right h _

/-- The exponential integral bound on any open subset of an enclosing
ball, with its original center and radius. This applies to extended-real
finite-energy potentials in every positive dimension. -/
theorem log_domain_of_full (h : FullLog) (hn : 0 < n) (hR : 0 < R) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hv : IsE1 Ω v) :
    (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-v z)) ≤
      volume (ball (0 : ComplexModel n) R) * ENNReal.ofReal (Real.exp
        (energyCoefficient n * (∫⁻ z, (-v z).toENNReal ∂domainMA hv).toReal + harmonicConstant n)) := by
  obtain ⟨p⟩ := hv.2
  rw [← domainEnergy_eq_integral hn (origin_bound a hΩ) hv,
    domainEnergy_eq_iSup hn (origin_bound a hΩ) p]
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
  refine (log_bounded_from_ball h hn hR hΩ (p.term_mem j)).trans ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono p.energyBound.ne (le_iSup (fun i => boundedEnergy (p.term_mem i)) j))
    (by unfold energyCoefficient; positivity)) _

variable {W : Opens (ComplexModel n)}

private theorem smooth_partition {r : ℝ}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 r)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W) (hs : ContDiffOn ℝ ∞ u W)
    (hne : (Ω : Set (ComplexModel n)).Nonempty) :
    0 < (∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) ∧
    (∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) =
      (∫⁻ z in (Ω : Set (ComplexModel n)), EReal.exp (-(u z : EReal))).toReal := by
  have hc : IsCompact (closure (Ω : Set (ComplexModel n))) :=
    (isCompact_closedBall (0 : ComplexModel n) r).of_isClosed_subset isClosed_closure
      (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)
  have hi : IntegrableOn (fun z => Real.exp (-u z)) (Ω : Set (ComplexModel n)) volume :=
    ((Real.continuous_exp.comp_continuousOn
      (hs.continuousOn.mono hW).neg).integrableOn_compact hc).mono_set subset_closure
  have hp : 0 ≤ᵐ[volume.restrict (Ω : Set (ComplexModel n))] (fun z => Real.exp (-u z)) :=
    Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae hp hi).mpr
    exact (Ω.isOpen.measure_pos volume hne).trans_le
      (measure_mono (fun z hz => ⟨(Real.exp_pos _).ne', hz⟩))
  · rw [integral_eq_lintegral_of_nonneg_ae hp hi.aestronglyMeasurable]
    simp only [← EReal.coe_neg, EReal.exp_coe]

private theorem domain_coefficient_identity (n : ℕ) :
    logCoefficient n * ((2 * Real.pi)^n / ((n : ℝ) + 1)) = energyCoefficient n := by
  rw [logCoefficient, energyCoefficient, mul_pow (2 * Real.pi), pow_succ]
  field_simp

/-- Corollary 7.3 in the manuscript's normalization. The test may vanish
identically. The only nonemptiness requirement is on the domain, to form
the average. No boundary convexity is required for this estimate. -/
theorem log_domain_smooth_of_full (h : FullLog) (hn : 0 < n) (hR : 0 < R)
    {a : ComplexModel n} (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    (hne : (Ω : Set (ComplexModel n)).Nonempty)
    (hW : closure (Ω : Set (ComplexModel n)) ⊆ W) (hs : ContDiffOn ℝ ∞ u W)
    (hp : PshLines.PlurisubharmonicOn (fun z => (u z : EReal)) Ω)
    (hz : EqOn u 0 (frontier (Ω : Set (ComplexModel n)))) :
    Real.log ((∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) /
        (volume (Ω : Set (ComplexModel n))).toReal) ≤
      logCoefficient n * ((2 * Real.pi)^n / ((n : ℝ) + 1) *
        (boundedEnergy (smooth_memE0 (origin_bound a hΩ) hW hs hp hz)).toReal) +
        harmonicConstant n +
        Real.log ((volume (ball (0 : ComplexModel n) R)).toReal /
          (volume (Ω : Set (ComplexModel n))).toReal) := by
  have hu := smooth_memE0 (origin_bound a hΩ) hW hs hp hz
  obtain ⟨hZ,hEq⟩ := smooth_partition (origin_bound a hΩ) hW hs hne
  have hvol : 0 < (volume (Ω : Set (ComplexModel n))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
      ((measure_mono hΩ).trans_lt measure_ball_lt_top).ne
  have hball : 0 < (volume (ball (0 : ComplexModel n) R)).toReal :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.2 hR)).ne'
      measure_ball_lt_top.ne
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top).ne
    (log_bounded_from_ball h hn hR hΩ hu)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hb
  rw [← mul_assoc (logCoefficient n), domain_coefficient_identity]
  apply (Real.log_le_iff_le_exp (div_pos hZ hvol)).mpr
  rw [hEq, Real.exp_add, Real.exp_log (div_pos hball hvol), ← mul_div_assoc, mul_comm (Real.exp _)]
  exact div_le_div_of_nonneg_right hb hvol.le

/-- The matching obstruction with the same normalized average and
paper energy. One nonzero smooth test suffices for the fixed domain.
The proposed smaller coefficient need not be nonnegative. -/
theorem log_domain_smooth_sharp (hn : 0 < n) {a : ComplexModel n}
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R)
    {ψ : ComplexModel n → ℝ} (h : TestDomain Ω ψ W)
    {A : ℝ} (hA : A < logCoefficient n) (C : ℝ) :
    ∃ (u : ComplexModel n → ℝ) (hu : TestDomain Ω u W),
      A * ((2 * Real.pi)^n / ((n : ℝ) + 1) *
        (boundedEnergy (hu.mem (origin_bound a hΩ))).toReal) + C <
        Real.log ((∫ z in (Ω : Set (ComplexModel n)), Real.exp (-u z)) /
          (volume (Ω : Set (ComplexModel n))).toReal) := by
  obtain ⟨x,hx,_⟩ := h.nonzero
  have hne : (Ω : Set (ComplexModel n)).Nonempty := ⟨x,hx⟩
  have hvol : 0 < (volume (Ω : Set (ComplexModel n))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
      ((measure_mono hΩ).trans_lt measure_ball_lt_top).ne
  let c := A * ((2 * Real.pi)^n / ((n : ℝ) + 1))
  have hc : max 0 c < energyCoefficient n := by
    rw [← domain_coefficient_identity]
    exact max_lt (by unfold logCoefficient; positivity)
      (mul_lt_mul_of_pos_right hA (by positivity))
  obtain ⟨u,hu,_,hfail⟩ := domain_log_sharp hn (origin_bound a hΩ) h
    (le_max_left 0 c) hc (C + Real.log (volume (Ω : Set (ComplexModel n))).toReal)
  obtain ⟨hZ,hEq⟩ := smooth_partition (origin_bound a hΩ) hu.neighborhood hu.smooth hne
  refine ⟨u,hu,?_⟩
  rw [Real.log_div hZ.ne' hvol.ne', hEq, ← mul_assoc A, lt_sub_iff_add_lt, add_assoc]
  exact lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_of_nonneg_right (le_max_right 0 c) ENNReal.toReal_nonneg) _) hfail

end PaperAudit

#print axioms PaperAudit.log_domain_of_full
#print axioms PaperAudit.log_domain_smooth_of_full
#print axioms PaperAudit.log_domain_smooth_sharp
