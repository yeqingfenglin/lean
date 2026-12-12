import CriticalMT.DiscGreenLayer
import KEBall.BrezisMerleDiscMass

/-!
# The weak exponential estimate on the disc with prefactor e

The Green test and probability normalization are adapted from the
KE-ball-symmetry-lean modules BrezisMerleDisc and BrezisMerleDiscMass
(Apache 2.0). Integrating the excess over a threshold gives the factor
e after choosing the threshold one unit below the normalized level.
-/

set_option autoImplicit false

open Filter KEBall KEBall.BrezisMerle MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian Topology

namespace CriticalMT

private theorem excess_of_average {μ : Measure (E 1)} [IsProbabilityMeasure μ]
    {L : E 1 → ℝ} (hi : Integrable L μ) {b : ℝ}
    (hle : (∫ x, L x ∂μ) ≤ b) (t : ℝ) :
    ENNReal.ofReal (-b - t) ≤ ∫⁻ x, ENNReal.ofReal (-L x - t) ∂μ := by
  let p := fun x => -L x - t
  have hp : Integrable p μ := hi.neg.sub (integrable_const t)
  have hpos : Integrable (fun x => max (p x) 0) μ := hp.pos_part
  have h : -b - t ≤ ∫ x, p x ∂μ := by
    dsimp only [p]
    rw [integral_sub (show Integrable (fun x => -L x) μ from hi.neg) (integrable_const t),
      integral_neg, integral_const,
      probReal_univ, one_smul]
    exact sub_le_sub (neg_le_neg hle) le_rfl
  refine (ENNReal.ofReal_le_ofReal (h.trans (integral_mono hp hpos
    (fun x => le_max_left _ _)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (max (p x) 0) ≤ ENNReal.ofReal (p x)
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_le le_rfl bot_le

private theorem disc_average_layer {μ : Measure (E 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ unitBall 1)
    {S : Set (E 1)} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) {w : E 1 → ℝ}
    (hi : ∀ z, Integrable (regularizedDiscGreen ε z) μ)
    (hle : ∀ z ∈ S, (∫ a, regularizedDiscGreen ε z a ∂μ) ≤ w z) :
    (∫⁻ z in S, ENNReal.ofReal (-w z - t) ∂volume) ≤
      ENNReal.ofReal (Real.pi * Real.exp (-t)) := by
  let F := fun z a => ENNReal.ofReal (-regularizedDiscGreen ε z a - t)
  have hG : Measurable (Function.uncurry (regularizedDiscGreen ε)) := by
    have hN : Continuous (fun p : E 1 × E 1 => ‖p.2 - p.1‖ ^ 2 + ε) := by fun_prop
    have hD : Continuous (fun p : E 1 × E 1 => discGreenDenominator p.1 p.2 + ε) := by
      unfold discGreenDenominator
      fun_prop
    exact (Real.measurable_log.comp hN.measurable).sub (Real.measurable_log.comp hD.measurable)
  have hF : Measurable (Function.uncurry F) := (hG.neg.sub_const t).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z in S, ∫⁻ a, F z a ∂μ ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with z hz
      exact excess_of_average (hi z) (hle z hz) t
    _ = ∫⁻ a, ∫⁻ z in S, F z a ∂volume ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ _a, ENNReal.ofReal (Real.pi * Real.exp (-t)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with a ha
      exact (setLIntegral_le_lintegral S _).trans (disc_green_layer ha hε ht)
    _ = _ := by simp

private theorem green_laplacian_div_mass_integrable {u : E 1 → ℝ} (hu : ContDiff ℝ 2 u)
    (t : ℝ) : IntegrableOn (fun x => Δ u x / (4 * Real.pi * t)) (unitBall 1) :=
  ((continuous_laplacian hu).div_const _ |>.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : E 1) 1)).mono_set ball_subset_closedBall

set_option maxHeartbeats 900000 in
/-- The exact-mass disc estimate obtained by integrating the Green layers. -/
theorem disc_green_exact {u : E 1 → ℝ} (hu : ContDiff ℝ 2 u)
    {δ b : ℝ} (hBoundary : ∀ x ∈ unitSphere 1, -δ ≤ u x)
    (hΔ : ∀ x ∈ unitBall 1, 0 ≤ Δ u x) (ht₀ : 0 < discMass u)
    {S : Set (E 1)} (hS : MeasurableSet S) (hSB : S ⊆ unitBall 1)
    (hsub : ∀ x ∈ S, u x + δ ≤ -b) :
    (volume S).toReal ≤ Real.exp 1 * Real.pi * Real.exp (-b / discMass u) := by
  let m := discMass u
  have hm : 0 < m := ht₀
  let t := b / m - 1
  have hfactor : Real.exp 1 * Real.pi * Real.exp (-b / discMass u) =
      Real.pi * Real.exp (-t) := by
    rw [show -t = 1 + -b / discMass u by dsimp [t, m]; ring, Real.exp_add]
    ring
  rw [hfactor]
  by_cases ht : 0 ≤ t
  case neg =>
    have hSπ : (volume S).toReal ≤ Real.pi := by
      have h : (volume S).toReal ≤ (volume (unitBall 1)).toReal :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hSB)
      rw [volume_unitBall 1 (by decide)] at h
      simpa [ENNReal.toReal_ofReal, Real.pi_pos.le] using h
    exact hSπ.trans (le_mul_of_one_le_right Real.pi_pos.le
      (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (not_le.mp ht).le)))
  let ρ : E 1 → ℝ := fun x => Δ u x / (4 * Real.pi * m)
  let ν : Measure (E 1) := volume.restrict (unitBall 1)
  let μ : Measure (E 1) := ν.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hρ : Continuous ρ := (continuous_laplacian hu).div_const _
  have hν : ∀ᵐ x ∂ν, x ∈ unitBall 1 := ae_restrict_mem measurableSet_ball
  have hρ₀ : 0 ≤ᵐ[ν] ρ := hν.mono fun x hx => div_nonneg (hΔ x hx) (by positivity)
  have hρi : Integrable ρ ν := green_laplacian_div_mass_integrable hu m
  have hρmass : (∫ x, ρ x ∂ν) = 1 := by
    change (∫ x in unitBall 1, Δ u x / (4 * Real.pi * m)) = 1
    rw [integral_div]
    have heq : (∫ x in unitBall 1, Δ u x) = (4 * Real.pi) * m := by
      dsimp only [m, discMass]
      have hp := Real.pi_pos
      field_simp
    rw [heq, div_self (by positivity)]
  have : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρi hρ₀, hρmass, ENNReal.ofReal_one]⟩
  have hμ : ∀ᵐ x ∂μ, x ∈ unitBall 1 :=
    (withDensity_absolutelyContinuous ν _).ae_le hν
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hε (k : ℕ) : 0 < ε k := inv_pos.mpr (by positivity : 0 < (k : ℝ) + 1)
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  let v (k : ℕ) (z : E 1) : ℝ :=
    ∫ x in unitBall 1, (Δ (regularizedDiscGreen (ε k) z) x / (4 * Real.pi)) * (u x + δ)
  have hv (k : ℕ) : Measurable (v k) := by
    have h : Measurable (fun p : E 1 × E 1 =>
        (Δ (regularizedDiscGreen (ε k) p.1) p.2 / (4 * Real.pi)) * (u p.2 + δ)) :=
      ((measurable_laplacian_regularizedDiscGreen (hε k)).div_const _).mul
        ((hu.continuous.measurable.comp measurable_snd).add_const δ)
    exact h.stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  have hbound (k : ℕ) :
      (∫⁻ z in S, ENNReal.ofReal (-(v k z / m) - t) ∂volume) ≤
        ENNReal.ofReal (Real.pi * Real.exp (-t)) := by
    let L := regularizedDiscGreen (ε k)
    have hLρ (z : E 1) : Integrable (fun x => ρ x * L z x) ν := by
      have h : Continuous (fun x => ρ x * L z x) :=
        hρ.mul (regularizedDiscGreen_contDiff (hε k) z).continuous
      exact (h.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E 1) 1)).mono_set ball_subset_closedBall
    have hA (z : E 1) : (fun x => (ENNReal.ofReal (ρ x)).toReal • L z x) =ᵐ[ν]
        fun x => ρ x * L z x := hρ₀.mono fun x hx => by
      dsimp only
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    have hLi (z : E 1) : Integrable (L z) μ := by
      change Integrable (L z) (ν.withDensity fun x => ENNReal.ofReal (ρ x))
      rw [integrable_withDensity_iff_integrable_smul' (μ := ν) (g := L z)
        hρ.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact (hLρ z).congr (hA z).symm
    have hdom (z : E 1) (hz : z ∈ unitBall 1) : (∫ a, L z a ∂μ) ≤ v k z / m := by
      let G := regularizedDiscGreen (ε k) z
      have hg := integral_regularizedDiscGreen_mul_laplacian_le hu (hε k) hBoundary
        (ball_subset_closedBall hz)
      rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_congr_ae (hA z)]
      have hleft : (∫ x, ρ x * L z x ∂ν) =
          (∫ x in unitBall 1, L z x * Δ u x) / (4 * Real.pi * m) := by
        rw [← integral_div]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp [ρ]; ring
      rw [hleft]
      have hright : v k z / m = (∫ x in unitBall 1, (u x + δ) * Δ G x) / (4 * Real.pi * m) := by
        have hEq (x : E 1) : (Δ G x / (4 * Real.pi)) * (u x + δ) =
            ((u x + δ) * Δ G x) / (4 * Real.pi) := by ring
        change (∫ x in unitBall 1, (Δ G x / (4 * Real.pi)) * (u x + δ)) / m = _
        simp_rw [hEq, integral_div]
        ring
      rw [hright]
      exact div_le_div_of_nonneg_right hg (by positivity)
    exact disc_average_layer hμ hS (hε k) ht (w := fun z => v k z / m)
      hLi (fun z hz => hdom z (hSB hz))
  let F (k : ℕ) (z : E 1) := ENNReal.ofReal (-(v k z / m) - t)
  have hF (k : ℕ) : Measurable (F k) := ((hv k).div_const m).neg.sub_const t |>.ennreal_ofReal
  have hconv (z : E 1) (hz : z ∈ unitBall 1) :
      Tendsto (fun k => F k z) atTop (𝓝 (ENNReal.ofReal (-((u z + δ) / m) - t))) :=
    ENNReal.tendsto_ofReal
      (((tendsto_integral_laplacian_regularizedDiscGreen
        (hu.continuous.add continuous_const) hz hε hε₀).div_const m).neg.sub_const t)
  have harea : volume S ≤ ENNReal.ofReal (Real.pi * Real.exp (-t)) := by
    calc
      _ = ∫⁻ _z in S, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ z in S, liminf (fun k => F k z) atTop ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        rw [(hconv z (hSB hz)).liminf_eq, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have h := div_le_div_of_nonneg_right (hsub z hz) hm.le
        rw [neg_div] at h
        dsimp only [t]
        linarith
      _ ≤ liminf (fun k => ∫⁻ z in S, F k z ∂volume) atTop := lintegral_liminf_le hF
      _ ≤ _ := liminf_le_of_le (h := fun r hr => by
        obtain ⟨k, hk⟩ := hr.exists
        exact hk.trans (hbound k))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top harea).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end CriticalMT
