import CriticalMT.LogEndpoint
import CriticalMT.InteriorSpike

/-!
# The exact logarithmic deficit of disc bubbles

In complex dimension one, the logarithmic inequality with the sharp
energy coefficient can have no additive constant below one.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped Interval ENNReal ComplexOrder
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT

theorem disc_energy_exact {b : ℝ} (hb : 0 < b) :
    smoothEnergy (radialPotential 1 b) = 4 * (Real.log (1+b) - b / (1+b)) := by
  let g (s : ℝ) := -(4*b) * Real.log ((1+b*s)/(1+b)) / (1+b*s)^2
  let F (s : ℝ) := 4 * (Real.log ((1+b*s)/(1+b))+1) / (1+b*s)
  have hden (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1+b*s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le hs.1)
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := by
    have hc : ContinuousOn (fun s => 1+b*s) (Icc (0:ℝ) 1) := by fun_prop
    exact (continuousOn_const.mul ((hc.div_const _).log (fun s hs =>
      (div_pos (hden s hs) (by positivity : 0 < 1+b)).ne'))).div (hc.pow 2)
        (fun s hs => pow_ne_zero 2 (hden s hs).ne')
  have hF (s : ℝ) (hs : s ∈ [[(0:ℝ),1]]) : HasDerivAt F (g s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hp := hden s hs
    have hd := ((hasDerivAt_id' s).const_mul b).const_add 1
    have hl := (hd.div_const (1+b)).log (div_pos hp (by positivity : 0 < 1+b)).ne'
    have h := (((hl.add_const 1).const_mul 4).div hd hp.ne')
    unfold F g
    convert h using 1 <;> try rfl
    field_simp
    ring
  have hsol := radial_isSolution 1 hb
  have hmeas : AEMeasurable
      (fun x => ENNReal.ofReal (radialCoefficient 1 b * Real.exp (-radialPotential 1 b x)))
      ((volume0 1).restrict (unitBall 1)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (smooth_radialPotential 1 hb).continuous.neg)).measurable.ennreal_ofReal.aemeasurable
  unfold smoothEnergy
  rw [hsol.d0TopMeasure_eq, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  have he (x : E 1) :
      (ENNReal.ofReal (radialCoefficient 1 b * Real.exp (-radialPotential 1 b x))).toReal •
        -radialPotential 1 b x = g (‖x‖^2) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hsol.1.le (Real.exp_pos _).le),smul_eq_mul,
      radial_exp_neg 1 hb]
    norm_num [radialCoefficient,radialPotential,g]
    field_simp
    ring
  simp_rw [he]
  have hi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  rw [integral_volume0_sqNorm (by decide : 0 < 1) g hg]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  simp only [F,mul_one,mul_zero,add_zero,div_self (show 1+b ≠ 0 by positivity),
    Real.log_one,zero_add,one_div,Real.log_inv,div_one]
  field_simp
  ring

theorem disc_deficit (b : ℝ) (hb : 0 < b) :
    ∃ u : ComplexModel 1 → EReal, ∃ hu : IsE1 (complexUnitBall 1) u,
      meanExp u = ENNReal.ofReal (1+b) ∧
      Real.log (meanExp u).toReal - logCoefficient 1 * paperEnergy hu = b / (1+b) := by
  let v := radialPotential 1 b
  let u := realModelPotential v
  have hv : SmoothNear (closedUnitBall 1) v := (radial_isSolution 1 hb).2.1
  have hE0 := isE0_onBall_of_smooth_real_model hv
    (fun x _ => (radial_complexHessian_posDef 1 hb x).posSemidef)
    (fun _ hx => radial_boundary_zero 1 hb hx)
  have hu : IsE1 (complexUnitBall 1) u := hE0.isE1
  refine ⟨u,hu,?_⟩
  have he : meanExp u = ENNReal.ofReal (1+b) := by
    rw [meanExp_eq,exponentialIntegral]
    have hi : IntegrableOn (fun x => Real.exp (-v x)) (unitBall 1) (volume0 1) :=
      Integrable.of_integral_ne_zero ((disc_exp_radial b hb).symm ▸ (by positivity : 1+b ≠ 0))
    rw [← disc_exp_radial b hb,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall 1))] with x hx
    simp only [finiteEnergyWeight,if_pos hx,ENNReal.rpow_one,u,realModelPotential,
      LinearIsometryEquiv.symm_apply_apply,expNeg_coe]
  refine ⟨he,?_⟩
  rw [he, ENNReal.toReal_ofReal (by positivity),log_energy_eq,
    energy_realModelPotential (by decide) hv hE0,disc_energy_exact hb]
  norm_num [energyCoefficient]
  ring

theorem disc_additive_lower {C : ℝ}
    (h : ∀ (u : ComplexModel 1 → EReal) (hu : IsE1 (complexUnitBall 1) u),
      Real.log (meanExp u).toReal ≤ logCoefficient 1 * paperEnergy hu + C) : 1 ≤ C := by
  by_contra! hc
  obtain ⟨b,hb⟩ := exists_gt (max 0 (C/(1-C)))
  obtain ⟨hb₀,hb'⟩ := max_lt_iff.mp hb
  rw [div_lt_iff₀ (by linarith)] at hb'
  obtain ⟨u,hu,_,he⟩ := disc_deficit b hb₀
  have hlt : C < b/(1+b) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [h u hu]

end CriticalMT
