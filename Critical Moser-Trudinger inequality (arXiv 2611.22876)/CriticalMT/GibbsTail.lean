import CriticalMT.DiscLog

/-!
# Bounds for tails of the Gibbs measure

The logarithmic inequality applied to four times a finite-energy potential
gives a finite fourth exponential moment. We split the integrand at a
variable level. This gives both exponential decay in the depth and a bound
in terms of the square root of the normalized sublevel volume.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak

/-- The right-hand side of the weak equation, with a positive constant
multiplying the Gibbs weight. -/
def rhs {n : ℕ} (u : ComplexModel n → EReal) (c : ℝ) : Measure (ComplexModel n) :=
  (volume.restrict (complexUnitBall n : Set (ComplexModel n))).withDensity
    (fun z => ENNReal.ofReal c * EReal.exp (-u z))

/-- Integral of the positive part of the excess depth. -/
def rhsTail {n : ℕ} (u : ComplexModel n → EReal) (c t : ℝ) :=
  ∫⁻ z, ENNReal.ofReal (-(u z).toReal - t) ∂rhs u c

variable {n : ℕ} {u : ComplexModel n → EReal} {c t : ℝ}

private def fourth (u : ComplexModel n → EReal) : ℝ≥0∞ :=
  ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)), EReal.exp (-(((4:ℝ):EReal) * u z))

private theorem fourth_lt_top (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) :
    fourth u < ⊤ := by
  let v := fun z => ((4:ℝ):EReal) * u z
  have hv : IsE1 (complexUnitBall n) v := hu.const_mul (by norm_num : (0:ℝ) < 4)
  have hf : meanExp v < ⊤ := by
    by_cases h : n = 1
    · subst n
      exact (disc_log_bound hv).1
    exact (log_endpoint (by omega) hv).1
  unfold meanExp at hf
  exact ENNReal.lt_top_of_mul_ne_top_right hf.ne
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private theorem measurable_on_ball (hu : IsE1 (complexUnitBall n) u) :
    AEMeasurable u (volume.restrict (complexUnitBall n : Set (ComplexModel n))) := by
  apply aemeasurable_restrict_of_measurable_subtype (complexUnitBall n).isOpen.measurableSet
  exact (upperSemicontinuousOn_iff_restrict.mpr hu.1.upperSemicontinuousOn).measurable

private theorem open_strict_sublevel (hu : IsE1 (complexUnitBall n) u) (t : ℝ) :
    IsOpen {x ∈ complexUnitBall n | u x < ((-t : ℝ) : EReal)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hi := hu.1.upperSemicontinuousOn x hx.1 ((-t : ℝ) : EReal) hx.2
  rw [(complexUnitBall n).isOpen.nhdsWithin_eq hx.1] at hi
  filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx.1,hi] with z hz h
  exact ⟨hz,h⟩

/-- The density and the positive part of the excess are measurable on the
ball, even though the potential is specified only there. -/
theorem rhsTail_eq (hu : IsE1 (complexUnitBall n) u) (c t : ℝ) :
    rhsTail u c t = ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
      ENNReal.ofReal c * EReal.exp (-u z) * ENNReal.ofReal (-(u z).toReal - t) := by
  have hm := measurable_on_ball hu
  exact lintegral_withDensity_eq_lintegral_mul₀
    (aemeasurable_const.mul (EReal.measurable_exp.comp_aemeasurable hm.neg))
    (((measurable_ereal_toReal.comp_aemeasurable hm).neg.sub aemeasurable_const).ennreal_ofReal)

/-- On the active sublevel, the integrand is bounded by c times exp(-2x).
Below the splitting threshold use a constant, above it use the fourth
moment with an exponentially small prefactor. -/
private theorem pointwise {L x : ℝ} (hc : 0 < c) (ht : 0 < t)
    {α : Type*} {K : Set α} {z : α} (h : x < -t → z ∈ K ∨ -4*t ≤ L) :
    ENNReal.ofReal c * EReal.exp (-(x:EReal)) * ENNReal.ofReal (-x - t) ≤
      K.indicator (fun _ => ENNReal.ofReal (c * Real.exp (-(L/2)))) z +
        ENNReal.ofReal (c * Real.exp (L/2)) * EReal.exp (-(((4:ℝ):EReal) * (x:EReal))) := by
  by_cases hx : x < -t
  swap
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -x-t ≤ 0),mul_zero]
    exact bot_le
  rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe]
  have he : ENNReal.ofReal (-x-t) ≤ ENNReal.ofReal (Real.exp (-x)) :=
    ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x)])
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  by_cases hs : -(L/2) ≤ -x + -x
  · refine le_trans ?_ le_add_self
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hc.le)
  have hz : z ∈ K := (h hx).resolve_right (by linarith)
  rw [indicator_of_mem hz]
  refine le_trans ?_ le_self_add
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (le_of_not_ge hs)) hc.le)

private theorem split_estimate (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hc : 0 < c) (ht : 0 < t) (L : ℝ)
    {K : Set (ComplexModel n)} (hm : MeasurableSet K) (hK : K ⊆ complexUnitBall n)
    (h : ∀ z ∈ complexUnitBall n, u z < ((-t : ℝ) : EReal) → z ∈ K ∨ -4*t ≤ L) :
    rhsTail u c t ≤ ENNReal.ofReal (c * Real.exp (-(L/2))) * volume K +
      ENNReal.ofReal (c * Real.exp (L/2)) * fourth u := by
  let M := ENNReal.ofReal (c * Real.exp (-(L/2)))
  let D := ENNReal.ofReal (c * Real.exp (L/2))
  rw [rhsTail_eq hu]
  calc
    _ ≤ ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        K.indicator (fun _ => M) z + D * EReal.exp (-(((4:ℝ):EReal) * u z)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (complexUnitBall n).isOpen.measurableSet,
        E1_ae_ne_bot hn zero_lt_one (Subset.rfl :
          (complexUnitBall n : Set (ComplexModel n)) ⊆ ball 0 1) hu] with z hz hb
      have he := EReal.coe_toReal (hu.1 z hz).ne_top hb
      have hh (hx : (u z).toReal < -t) : z ∈ K ∨ -4*t ≤ L := by
        apply h z hz
        rw [← he]
        exact EReal.coe_lt_coe_iff.mpr hx
      simpa only [he] using pointwise hc ht hh
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hm),
        lintegral_indicator_const hm, Measure.restrict_apply hm, inter_eq_left.mpr hK,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

/-- With L = -2t the fourth moment controls the whole active sublevel. -/
private theorem depth_bound (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hc : 0 < c) (ht : 0 < t) :
    rhsTail u c t ≤ ENNReal.ofReal (c * Real.exp (-t)) * fourth u := by
  have h := split_estimate hn hu hc ht (-2*t) MeasurableSet.empty (empty_subset _)
    (fun _ _ _ => Or.inr (by linarith))
  rwa [measure_empty, mul_zero, zero_add, show -2*t/2 = -t by ring] at h

theorem rhsTail_lt_top (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hc : 0 < c) (ht : 0 < t) : rhsTail u c t < ⊤ :=
  (depth_bound hn hu hc ht).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fourth_lt_top hn hu))

theorem rhsTail_tendsto (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hc : 0 < c) :
    Tendsto (fun t => (rhsTail u c t).toReal) atTop (𝓝 0) := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).mul_const (fourth u).toReal
  rw [mul_zero, zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fourth_lt_top hn hu)).ne
    (depth_bound hn hu hc hs)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- The tail is controlled by the square root of any upper bound on the
normalized volume of the strict sublevel. The constant is uniform in both
the depth and the logarithm of the volume bound. -/
theorem tail_bound {n : ℕ} (hn : 0 < n) {u : ComplexModel n → EReal}
    (hu : IsE1 (complexUnitBall n) u) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t L : ℝ, 0 < t →
      (ballVolume {x ∈ complexUnitBall n | u x < ((-t : ℝ) : EReal)}).toReal ≤ Real.exp L →
      (rhsTail u c t).toReal ≤ C * Real.exp (L/2) := by
  let W := (n.factorial : ℝ) / Real.pi^n
  have hW : 0 < W := by unfold W; positivity
  refine ⟨c * (W⁻¹ + (fourth u).toReal),by positivity,fun t L ht hv => ?_⟩
  let K := {x ∈ complexUnitBall n | u x < ((-t : ℝ) : EReal)}
  have hopen : IsOpen K := open_strict_sublevel hu t
  have hK : K ⊆ complexUnitBall n := fun _ hx => hx.1
  have hfin : volume K < ⊤ := (measure_mono hK).trans_lt measure_ball_lt_top
  have hvol : (volume K).toReal ≤ W⁻¹ * Real.exp L := by
    rw [ballVolume_eq hopen.measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hW.le] at hv
    rwa [inv_mul_eq_div, le_div_iff₀ hW, mul_comm]
  have h := split_estimate hn hu hc ht L hopen.measurableSet hK
    (fun _ hz hx => Or.inl ⟨hz,hx⟩)
  have h₁ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c * Real.exp (-(L/2)))) hfin
  have h₂ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c * Real.exp (L/2)))
    (fourth_lt_top hn hu)
  have hb := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩).ne h
  rw [ENNReal.toReal_add h₁.ne h₂.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hb
  refine hb.trans ?_
  calc
    _ ≤ c * Real.exp (-(L/2)) * (W⁻¹ * Real.exp L) +
        c * Real.exp (L/2) * (fourth u).toReal := by gcongr
    _ = _ := by
      have he : Real.exp (-(L/2)) * Real.exp L = Real.exp (L/2) := by
        rw [← Real.exp_add, show -(L/2) + L = L/2 by ring]
      linear_combination c * W⁻¹ * he

theorem rhsTail_antitone (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c) :
    AntitoneOn (fun t => (rhsTail u c t).toReal) (Set.Ioi 0) := by
  intro s hs t _ hst
  apply ENNReal.toReal_mono (rhsTail_lt_top hn hu hc hs).ne
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_sub_left hst _)

/-- If the Gibbs tail vanishes, positivity rules out the strict sublevel
almost everywhere. Upper semicontinuity then rules it out everywhere,
including at possible poles. -/
theorem rhsTail_zero_bound (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (hc : 0 < c) (hz : (rhsTail u c t).toReal = 0) (ht : 0 < t) :
    ∀ z ∈ complexUnitBall n, ((-t : ℝ) : EReal) ≤ u z := by
  have he := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right
    (rhsTail_lt_top hn hu hc ht).ne
  rw [rhsTail_eq hu] at he
  have hm := measurable_on_ball hu
  have hmeas : AEMeasurable (fun z =>
      ENNReal.ofReal c * EReal.exp (-u z) * ENNReal.ofReal (-(u z).toReal - t))
      (volume.restrict (complexUnitBall n : Set (ComplexModel n))) :=
    (aemeasurable_const.mul (EReal.measurable_exp.comp_aemeasurable hm.neg)).mul
      (((measurable_ereal_toReal.comp_aemeasurable hm).neg.sub aemeasurable_const).ennreal_ofReal)
  have ha : ∀ᵐ z ∂volume.restrict (complexUnitBall n : Set (ComplexModel n)),
      ((-t : ℝ) : EReal) ≤ u z := by
    filter_upwards [(lintegral_eq_zero_iff' hmeas).mp he,
      ae_restrict_mem (complexUnitBall n).isOpen.measurableSet,
      E1_ae_ne_bot hn zero_lt_one (Subset.rfl :
        (complexUnitBall n : Set (ComplexModel n)) ⊆ ball 0 1) hu] with z hzero hmem hb
    have hcoe := EReal.coe_toReal (hu.1 z hmem).ne_top hb
    by_contra! hlt
    have hlt' : (u z).toReal < -t := EReal.coe_lt_coe_iff.mp (hcoe.trans_lt hlt)
    have hp : 0 < EReal.exp (-u z) := by
      rw [← hcoe, ← EReal.coe_neg, EReal.exp_coe]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' hp.ne')
      (ENNReal.ofReal_pos.mpr (show 0 < -(u z).toReal - t by linarith)).ne' hzero
  rw [ae_restrict_iff' (complexUnitBall n).isOpen.measurableSet, ae_iff] at ha
  have hnull : volume {x ∈ complexUnitBall n | u x < ((-t : ℝ) : EReal)} = 0 := by
    simp only [Classical.not_imp, not_le] at ha
    exact ha
  intro z hmem
  exact le_of_not_gt fun hlt =>
    ((open_strict_sublevel hu t).measure_pos volume ⟨z,hmem,hlt⟩).ne' hnull

end CriticalMT.Weak
