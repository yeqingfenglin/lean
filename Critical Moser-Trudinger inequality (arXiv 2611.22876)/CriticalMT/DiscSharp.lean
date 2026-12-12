import CriticalMT.Sharp

/-!
# Sharpness on the complex disc

The explicit radial solution gives a smooth test even in dimension one.
Its exponential integral equals `1 + b`, its Monge–Ampère mass is at most
two, and its energy is at most `4 log (1 + b)`. These three estimates
suffice for the Young duality argument used in higher dimensions.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace KEBall KEBall.Cegrell KEBall.BedfordTaylor
open KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ComplexOrder ContDiff ENNReal Interval Topology

namespace CriticalMT

/-- Direct evaluation on the disc. The squared radius is uniform on
`[0,1]`, so the primitive is a rational function. -/
theorem disc_exp_radial (b : ℝ) (hb : 0 < b) :
    (∫ x in unitBall 1, Real.exp (-radialPotential 1 b x) ∂volume0 1) = 1 + b := by
  let f (s : ℝ) := ((1 + b) / (1 + b * s)) ^ 2
  let F (s : ℝ) := (1+b)^2 * s / (1 + b * s)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + b * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le hs.1)
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun s hs => (hd s hs).ne')).pow 2
  have hF (s : ℝ) (hs : s ∈ [[(0 : ℝ), 1]]) : HasDerivAt F (f s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hnum := (hasDerivAt_id' s).const_mul ((1+b)^2)
    have hden := ((hasDerivAt_id' s).const_mul b).const_add 1
    have h := hnum.div hden (hd s hs).ne'
    unfold f
    rw [div_pow]
    convert h using 1 <;> first | rfl | ring
  have hInt : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  simp_rw [radial_exp_neg 1 hb]
  change (∫ x in unitBall 1, f (‖x‖ ^ 2) ∂volume0 1) = 1 + b
  rw [integral_volume0_sqNorm (by decide : 0 < 1) f hf]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hInt]
  simp only [F, mul_zero, mul_one, zero_div, sub_zero]
  field_simp

private theorem disc_mass_bound {b : ℝ} (hb : 0 < b) :
    (d0TopMeasure (radialPotential 1 b)).restrict (unitBall 1) univ ≤ 2 := by
  have hsol := radial_isSolution 1 hb
  have hI := disc_exp_radial b hb
  have hInt : IntegrableOn (fun x => Real.exp (-radialPotential 1 b x)) (unitBall 1) (volume0 1) :=
    Integrable.of_integral_ne_zero (hI.symm ▸ (by positivity : 1 + b ≠ 0))
  rw [hsol.d0TopMeasure_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_mul hsol.1.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => (Real.exp_pos _).le),
    hI, ← ENNReal.ofReal_mul hsol.1.le, ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  norm_num [radialCoefficient]
  field_simp
  linarith

private theorem disc_energy_bound {b : ℝ} (hb : 0 < b) :
    smoothEnergy (radialPotential 1 b) ≤ 4 * Real.log (1+b) := by
  let μ := (d0TopMeasure (radialPotential 1 b)).restrict (unitBall 1)
  have hm : μ univ ≤ 2 := disc_mass_bound hb
  have : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofNat_lt_top⟩
  have hInt : Integrable (fun x => -radialPotential 1 b x) μ :=
    (smooth_radialPotential 1 hb).continuous.neg.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall (0 : E 1) 1) Metric.isOpen_ball.measurableSet
      Metric.ball_subset_closedBall (by rw [← Measure.restrict_apply_univ]; exact measure_ne_top μ _)
  have hl : 0 ≤ Real.log (1+b) := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∫ _x, 2 * Real.log (1+b) ∂μ := by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards with x
      have hb' : 1 ≤ 1 + b * ‖x‖ ^ 2 := le_add_of_nonneg_right (by positivity)
      simp only [radialPotential, Nat.cast_one, Real.log_div (zero_lt_one.trans_le hb').ne'
        (by positivity : 1 + b ≠ 0)]
      linarith [Real.log_nonneg hb']
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul, measureReal_def]
      have h := ENNReal.toReal_mono ENNReal.ofNat_ne_top hm
      rw [ENNReal.toReal_ofNat] at h
      nlinarith

private theorem disc_log_obstruction {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/4) (C : ℝ) :
    ∃ b > 0, c * smoothEnergy (radialPotential 1 b) + C < Real.log (1 + b) := by
  have hpos : 0 < 1 - 4 * c := by linarith
  obtain ⟨L, hL, hC⟩ := exists_gt (max 0 (C / (1 - 4 * c))) |>.imp
    (fun _ h => max_lt_iff.mp h)
  let b := Real.exp L - 1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr hL)
  refine ⟨b, hb, ?_⟩
  have heq : Real.log (1+b) = L := by rw [show 1+b = Real.exp L by dsimp [b]; ring, Real.log_exp]
  have h := mul_le_mul_of_nonneg_left (disc_energy_bound hb) hc
  rw [heq] at h ⊢
  linarith [(div_lt_iff₀ hpos).mp hC]

private theorem radial_as_test {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Ioo (0 : ℝ) 1, radialPotential 1 b = fun x => t * testPotential 1 t x := by
  let t := b / (1+b)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < 1+b)).mpr (by linarith)
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  let γ := ((1 : ℕ) + 1 : ℝ) * t
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ < ((1 : ℕ) + 1 : ℝ) := by dsimp [γ]; norm_num; linarith
  have hb' : γ / (((1 : ℕ) + 1 : ℝ) - γ) = b := by
    rw [div_eq_iff (sub_pos.mpr hγ').ne']
    dsimp [γ, t]
    field_simp
    ring
  have h := radial_scaled_eq_normalized (n := 1) hγ hγ'
  rw [hb'] at h
  funext x
  change _ = t * (((1 : ℕ)+1 : ℝ) * normalizedPotential 1 γ x)
  rw [← h]
  dsimp only [γ]
  field_simp

private theorem disc_radial_supercritical_unbounded {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ b > 0, ∃ c : ℝ, 0 < c ∧
      ∃ hu : IsE1 (complexUnitBall 1)
        (fun z => (c : EReal) * realModelPotential (radialPotential 1 b) z),
      energy hu ≤ 1 ∧ ENNReal.ofReal M <
        criticalIntegral a (fun z => (c : EReal) * realModelPotential (radialPotential 1 b) z) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hd : dualCoefficient 1 a < 1/4 := by
    have h := dualCoefficient_lt (n := 1) (by decide) (a := a) (by simpa using ha)
    norm_num at h
    linarith
  have hd₀ : 0 ≤ dualCoefficient 1 a := by unfold dualCoefficient; positivity
  obtain ⟨b, hb, hcounter⟩ := disc_log_obstruction hd₀ hd
    (dualCoefficient 1 a + Real.log (max 1 M))
  let v := radialPotential 1 b
  let u := realModelPotential v
  have hv : SmoothNear (closedUnitBall 1) v := (radial_isSolution 1 hb).2.1
  have hE0 := isE0_onBall_of_smooth_real_model hv
    (fun x _ => (radial_complexHessian_posDef 1 hb x).posSemidef)
    (fun _ hx => radial_boundary_zero 1 hb hx)
  have hu : IsE1 (complexUnitBall 1) u := hE0.isE1
  have hnp : ∀ᵐ x ∂(volume0 1).restrict (unitBall 1), u (complexCoordinates 1 x) ≤ 0 := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall 1))] with x hx
    apply hu.nonpositive_unitBall (by decide)
    change x ∈ (complexCoordinates 1) ⁻¹' (complexUnitBall 1 : Set (ComplexModel 1))
    rwa [preimage_complexUnitBall]
  have hI : (∫⁻ x in unitBall 1, EReal.exp (-u (complexCoordinates 1 x)) ∂volume0 1).toReal =
      1+b := by
    have hInt : IntegrableOn (fun x => Real.exp (-v x)) (unitBall 1) (volume0 1) :=
      Integrable.of_integral_ne_zero ((disc_exp_radial b hb).symm ▸ (by positivity : 1+b ≠ 0))
    simp only [u, realModelPotential, LinearIsometryEquiv.symm_apply_apply, ← EReal.coe_neg,
      EReal.exp_coe]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => (Real.exp_pos _).le),
      disc_exp_radial b hb, ENNReal.toReal_ofReal (by positivity)]
  have hlog : dualCoefficient 1 a * (energy hu).toReal +
      (dualCoefficient 1 a + Real.log (max 1 M)) <
      Real.log (∫⁻ x in unitBall 1, EReal.exp (-u (complexCoordinates 1 x)) ∂volume0 1).toReal := by
    rw [hI, energy_realModelPotential (by decide) hv hE0]
    exact hcounter
  obtain ⟨c, hc, hbound, hlarge⟩ := sharp_reduction (by decide : 0 < 1) ha₀
    ((volume0 1).restrict (unitBall 1)) (fun x => u (complexCoordinates 1 x))
    hnp (energy_lt_top (by decide) hu) M (by rw [hI]; positivity) hlog
  refine ⟨b, hb, c, hc, hu.const_mul hc, ?_, hlarge⟩
  rwa [energy_const_mul (by decide) hu hc]

/-- In dimension one the explicit radial tests already give divergence
at every coefficient above the critical value. -/
theorem disc_smooth_supercritical_unbounded {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∃ hu : IsE1 (complexUnitBall 1)
        (fun z => (c : EReal) * realModelPotential (testPotential 1 t) z),
      energy hu ≤ 1 ∧ ENNReal.ofReal M <
        criticalIntegral a (fun z => (c : EReal) * realModelPotential (testPotential 1 t) z) := by
  obtain ⟨b, hb, c, hc, hu, hbound, hlarge⟩ := disc_radial_supercritical_unbounded ha M
  let v := radialPotential 1 b
  let u := realModelPotential v
  obtain ⟨t, ht, htEq⟩ := radial_as_test hb
  refine ⟨t, ht, c*t, mul_pos hc ht.1, ?_⟩
  have heq : (fun z => ((c*t : ℝ) : EReal) * realModelPotential (testPotential 1 t) z) =
      (fun z => (c : EReal) * u z) := by
    funext z
    simp only [u, v, htEq, realModelPotential, EReal.coe_mul, mul_assoc]
  rw [heq]
  exact ⟨hu, hbound, hlarge⟩

/-- The counterexamples can be taken real-valued, smooth on a neighborhood
of the closed disc, and zero on the circle. -/
theorem smooth_disc_supercritical_unbounded {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ q : ComplexModel 1 → ℝ, ∃ hq : IsE0 (complexUnitBall 1) q,
      boundedEnergy hq ≤ 1 ∧ ENNReal.ofReal M < criticalIntegral a (fun x => (q x : EReal)) ∧
      ∃ W : Opens (ComplexModel 1), closure (complexUnitBall 1 : Set (ComplexModel 1)) ⊆ W ∧
        ContDiffOn ℝ ∞ q W ∧ EqOn q 0 (frontier (complexUnitBall 1 : Set (ComplexModel 1))) := by
  obtain ⟨b, hb, c, hc, hu, hbound, hlarge⟩ := disc_radial_supercritical_unbounded ha M
  let q (z : ComplexModel 1) := c * radialPotential 1 b ((complexCoordinates 1).symm z)
  have hq : IsE0 (complexUnitBall 1) q :=
    (isE0_onBall_of_smooth_real_model (radial_isSolution 1 hb).2.1
      (fun x _ => (radial_complexHessian_posDef 1 hb x).posSemidef)
      (fun _ hx => radial_boundary_zero 1 hb hx)).const_mul hc
  have heq : (fun z => (c : EReal) * realModelPotential (radialPotential 1 b) z) =
      (fun z => (q z : EReal)) := by
    funext z
    exact (EReal.coe_mul _ _).symm
  have hE : energy hq.isE1 ≤ 1 := by
    have h : ∃ hp : IsE1 (complexUnitBall 1)
        (fun z => (c : EReal) * realModelPotential (radialPotential 1 b) z), energy hp ≤ 1 :=
      ⟨hu, hbound⟩
    rw [heq] at h
    exact h.choose_spec
  rw [energy_eq_boundedEnergy (by decide) hq] at hE
  rw [heq] at hlarge
  refine ⟨q, hq, hE, hlarge, ⊤, by simp, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ q := contDiff_const.mul ((smooth_radialPotential 1 hb).comp
      (complexCoordinates 1).symm.toContinuousLinearEquiv.contDiff)
    exact hs.contDiffOn
  · intro z hz
    change z ∈ frontier (Metric.ball (0 : ComplexModel 1) 1) at hz
    rw [frontier_ball _ one_ne_zero] at hz
    have hzs : (complexCoordinates 1).symm z ∈ unitSphere 1 := by
      change dist ((complexCoordinates 1).symm z) 0 = 1
      rw [dist_zero_right, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hz
    change c * radialPotential 1 b ((complexCoordinates 1).symm z) = 0
    rw [radial_boundary_zero 1 hb hzs, mul_zero]

theorem disc_supercritical_unbounded {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ u : ComplexModel 1 → EReal, ∃ hu : IsE1 (complexUnitBall 1) u,
      energy hu ≤ 1 ∧ ENNReal.ofReal M < criticalIntegral a u := by
  obtain ⟨t, _, c, _, hu, hbound, hlarge⟩ := disc_smooth_supercritical_unbounded ha M
  exact ⟨_, hu, hbound, hlarge⟩

/-- The critical coefficient is sharp in every positive complex dimension. -/
theorem supercritical_unbounded_of_pos {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : (n : ℝ) < a) (M : ℝ) :
    ∃ u : ComplexModel n → EReal, ∃ hu : IsE1 (complexUnitBall n) u,
      energy hu ≤ 1 ∧ ENNReal.ofReal M < criticalIntegral a u := by
  by_cases h : n = 1
  · subst n
    exact disc_supercritical_unbounded (by simpa using ha) M
  exact supercritical_unbounded (by omega) ha M

end CriticalMT
