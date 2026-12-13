import CriticalMT.DiscSharp
import CriticalMT.Euclidean
import KEBall.BedfordTaylorBallDilation

/-!
# Interior radial tests in translated balls

The radial family, normalizations and the coordinate change follow KE-ball
(Apache 2.0). The mass bound is uniform in the location, scale and depth.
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

open scoped Interval

theorem bubble_integral (hn : 0 < n) (hb : 0 < b) :
    (∫ x in unitBall n, Real.exp (-radialPotential n b x) ∂volume0 n) = 1 + b := by
  let f (s : ℝ) := ((1 + b) / (1 + b * s)) ^ (n+1)
  let F (s : ℝ) := (1+b)^(n+1) * (s / (1 + b * s)) ^ n
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + b * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le hs.1)
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun s hs => (hd s hs).ne')).pow _
  have hF (s : ℝ) (hs : s ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt F ((n:ℝ) * s^(n-1) * f s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hden := ((hasDerivAt_id' s).const_mul b).const_add 1
    have h := (((hasDerivAt_id' s).div hden (hd s hs).ne').pow n).const_mul ((1+b)^(n+1))
    unfold f
    have he : n + 1 = n - 1 + 2 := by omega
    convert h using 1 <;> try rfl
    simp only [Pi.div_apply]
    rw [div_pow, div_pow, he, pow_add (1 + b * s)]
    field_simp [(hd s hs).ne']
    ring
  have hInt : IntervalIntegrable (fun s => (n:ℝ) * s ^ (n-1) * f s) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul (continuousOn_id.pow _)).mul hf
  simp_rw [radial_exp_neg n hb]
  change (∫ x in unitBall n, f (‖x‖ ^ 2) ∂volume0 n) = 1 + b
  rw [integral_volume0_sqNorm hn f hf, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hInt]
  simp only [F, mul_zero, mul_one, zero_div, zero_pow hn.ne', mul_zero, sub_zero, one_div,
    inv_pow, pow_succ]
  field_simp

theorem bubble_mass (hn : 0 < n) (hb : 0 < b) :
    (d0TopMeasure (radialPotential n b)).restrict (unitBall n) univ ≤
      ENNReal.ofReal (((n:ℝ)+1)^n) := by
  have hsol := radial_isSolution n hb
  have hI := bubble_integral hn hb
  have hInt : IntegrableOn (fun x => Real.exp (-radialPotential n b x)) (unitBall n) (volume0 n) :=
    Integrable.of_integral_ne_zero (hI.symm ▸ (by positivity : 1 + b ≠ 0))
  rw [hsol.d0TopMeasure_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_mul hsol.1.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => (Real.exp_pos _).le),
    hI, ← ENNReal.ofReal_mul hsol.1.le]
  apply ENNReal.ofReal_le_ofReal
  rw [radialCoefficient, pow_succ (1 + b), ← div_div,
    div_mul_cancel₀ _ (show 1 + b ≠ 0 by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb.le (by linarith : b ≤ 1+b) n) (by positivity))

def unitSpike (n : ℕ) (b : ℝ) : ComplexModel n → ℝ :=
  radialPotential n b ∘ (complexCoordinates n).symm

def spike (a : ComplexModel n) (r b : ℝ) (z : ComplexModel n) : ℝ :=
  unitSpike n b (r⁻¹ • (-a + z))

theorem spike_apply (z : ComplexModel n) :
    spike a r b z = ((n:ℝ)+1) * Real.log
      ((1+b*‖r⁻¹ • (-a+z)‖^2)/(1+b)) := by
  simp only [spike, unitSpike, Function.comp_apply, radialPotential,
    LinearIsometryEquiv.norm_map]

theorem unitSpike_smooth (hb : 0 < b) (n : ℕ) : ContDiff ℝ ∞ (unitSpike n b) :=
  (smooth_radialPotential n hb).comp (complexCoordinates n).symm.toContinuousLinearEquiv.contDiff

theorem spike_smooth (hb : 0 < b) (a : ComplexModel n) (r : ℝ) :
    ContDiff ℝ ∞ (spike a r b) :=
  (unitSpike_smooth hb n).comp ((contDiff_const.add contDiff_id).const_smul r⁻¹)

theorem unitSpike_psh (hb : 0 < b) (Ω : Opens (ComplexModel n)) :
    IsSmoothPshOn Ω (unitSpike n b) := by
  apply isSmoothPshOn_of_coordinateHessian (unitSpike_smooth hb n).contDiffOn
  intro z _
  let e := (complexCoordinates n).symm
  have he : complexCoordinates n (e z) = z := LinearIsometryEquiv.apply_symm_apply _ _
  unfold unitSpike
  rw [← he, complexHessian_coordinates ((smooth_radialPotential n hb).contDiffAt (x := e z))]
  exact (radial_complexHessian_posDef n hb (e z)).posSemidef

theorem spike_psh (hb : 0 < b) (a : ComplexModel n) (r : ℝ)
    (Ω : Opens (ComplexModel n)) : IsSmoothPshOn Ω (spike a r b) := by
  have hF : Differentiable ℂ (fun z : ComplexModel n => r⁻¹ • (-a + z)) := by
    let L : ComplexModel n →L[ℂ] ComplexModel n := ((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
    have he : (fun z : ComplexModel n => r⁻¹ • z) = L := by
      funext z
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ z
    exact (he.symm ▸ L.differentiable : Differentiable ℂ (fun z : ComplexModel n =>
      r⁻¹ • z)).comp (differentiable_const _ |>.add differentiable_id)
  apply isSmoothPshOn_of_psh (spike_smooth hb a r).contDiffOn
  exact (locallyBoundedPsh_comp_holomorphic
    (isLocallyBoundedPshOn_of_isSmoothPshOn (unitSpike_psh hb (⊤ : Opens (ComplexModel n))))
      hF.differentiableOn (fun _ _ => trivial : MapsTo (fun z => r⁻¹ • (-a + z)) Ω
        (⊤ : Opens (ComplexModel n)))).1

theorem lintegral_translate_ball (a : ComplexModel n) (r : ℝ) (f : ComplexModel n → ℝ≥0∞) :
    (∫⁻ z in ball a r, f z) = ∫⁻ z in ball 0 r, f (a+z) := by
  have h := ((measurePreserving_add_left (volume : Measure (ComplexModel n)) a).restrict_preimage
    (measurableSet_ball (x := a) (ε := r))).lintegral_comp_emb
      (MeasurableEquiv.addLeft a).measurableEmbedding f
  have he : (fun z => a + z) ⁻¹' ball a r = ball 0 r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rw [he] at h
  exact h.symm

theorem spike_mass (hn : 0 < n) (hr : 0 < r) (hb : 0 < b) (a : ComplexModel n) :
    topMeasure (isLocallyBoundedPshOn_of_isSmoothPshOn
      (spike_psh hb a r (ballDomain a r))) univ ≤ ENNReal.ofReal (((n:ℝ)+1)^n) := by
  let f := fun y : ComplexModel n => unitSpike n b (r⁻¹ • y)
  have hf : ContDiff ℝ 2 f := ((unitSpike_smooth hb n).comp (contDiff_id.const_smul r⁻¹)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have htr (z v w : ComplexModel n) :
      PshLines.realHessian (spike a r b) (a + z) v w = PshLines.realHessian f z v w := by
    change PshLines.realHessian (fun y => f (-a+y)) (a+z) v w = _
    simpa only [ContinuousLinearMap.id_apply, neg_add_cancel_left] using
      PshLines.realHessian_comp_affine hf (ContinuousLinearMap.id ℝ _) (-a) (a+z) v w
  have hd (z : ComplexModel n) : smoothDensity (spike a r b) (a+z) = smoothDensity f z := by
    have hH : PshLines.FirstPass.MongeAmpere.complexHessian (spike a r b) (a+z) =
        PshLines.FirstPass.MongeAmpere.complexHessian f z := by
      ext i j : 1
      simp only [PshLines.FirstPass.MongeAmpere.complexHessian, htr]
    rw [smoothDensity, smoothDensity, hH]
  have hs : IsSmoothPshOn (ballDomain 0 (r⁻¹ * r)) (unitSpike n b) := unitSpike_psh hb _
  have hmass := topMeasure_univ_ball_dilate (unitSpike_smooth hb n) (inv_pos.mpr hr) hs
  rw [topMeasure_univ_eq_lintegral_smoothDensity
    (isSmoothPshOn_ball_dilate (unitSpike_smooth hb n) (inv_pos.mpr hr) hs)] at hmass
  rw [topMeasure_univ_eq_lintegral_smoothDensity (spike_psh hb a r (ballDomain a r))]
  change (∫⁻ z in ball a r, ENNReal.ofReal (smoothDensity (spike a r b) z)) ≤ _
  rw [lintegral_translate_ball]
  simp_rw [hd]
  refine hmass.trans_le ?_
  rw [topMeasure_univ_eq_lintegral_smoothDensity hs]
  change (∫⁻ z in ball (0 : ComplexModel n) (r⁻¹*r), ENNReal.ofReal (smoothDensity (unitSpike n b) z)) ≤ _
  rw [inv_mul_cancel₀ hr.ne']
  have hq := unitSpike_psh hb (complexUnitBall n)
  unfold unitSpike at hq
  have H := topMeasure_univ_eq_lintegral_smoothDensity hq
  rw [topMeasure_eq_map_d0TopMeasure_unitBall hq, Measure.map_apply_of_aemeasurable
    (complexCoordinates n).continuous.aemeasurable MeasurableSet.univ, preimage_univ] at H
  exact H.symm.trans_le (bubble_mass hn hb)

/-- Exact volume dependence of the exponential integral on the inner ball. -/
theorem spike_exp (hn : 0 < n) (hr : 0 < r) (hb : 0 < b) (a : ComplexModel n) :
    (∫⁻ z in ball a r, ENNReal.ofReal (Real.exp (-spike a r b z))) =
      ENNReal.ofReal ((r^(2*n) * (Real.pi^n / (n.factorial : ℝ))) * (1 + b)) := by
  let F (z : ComplexModel n) := ENNReal.ofReal (Real.exp (-unitSpike n b z))
  have h0 : (∫⁻ z in ball (0 : ComplexModel n) 1, F z) =
      ENNReal.ofReal (Real.pi^n / (n.factorial : ℝ)) * ENNReal.ofReal (1+b) := by
    have hmap := ((complexCoordinates_measurePreserving n).restrict_preimage
      (complexUnitBall n).isOpen.measurableSet).lintegral_comp_emb
        (complexCoordinates n).toMeasurableEquiv.measurableEmbedding F
    rw [preimage_complexUnitBall] at hmap
    have hI := bubble_integral hn hb
    have hi : IntegrableOn (fun x => Real.exp (-radialPotential n b x)) (unitBall n) (volume0 n) :=
      Integrable.of_integral_ne_zero (hI.symm ▸ (by positivity : 1 + b ≠ 0))
    rw [← hI, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le),
      volume0, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),
      show Real.pi^n / (n.factorial : ℝ) * ((n.factorial : ℝ) / Real.pi^n) = 1 by field_simp,
      ENNReal.ofReal_one, one_mul]
    refine hmap.symm.trans ?_
    apply lintegral_congr
    intro x
    simp only [F, unitSpike, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [lintegral_translate_ball]
  have h := lintegral_smul_ball (volume : Measure (ComplexModel n))
    (fun z => F (r⁻¹ • z)) (R := 1) hr
  simp only [inv_smul_smul₀ hr.ne', mul_one, finrank_complexModel_real] at h
  rw [h0] at h
  simp only [spike, neg_add_cancel_left, ENNReal.ofReal_mul (show 0 ≤ r ^ (2*n) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ r^(2*n) * (Real.pi^n / (n.factorial : ℝ)) by positivity)]
  rw [mul_assoc]
  exact h.symm

end CriticalMT
