import CriticalMT.Domain
import CriticalMT.DiscWeak
import CriticalMT.Euclidean

/-!
# Sublevel volumes at a prescribed total Monge–Ampère mass

The sharp logarithmic estimate tests the truncation at the sublevel
itself. This removes any dependence on the energy or the depth of the
original potential. All masses in this module use the KE-ball convention.
-/

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace KEBall KEBall.BedfordTaylor KEBall.Cegrell
open KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u : ComplexModel n → ℝ}

/-- Normalized volume of a set of complex coordinates. -/
noncomputable def ballVolume (K : Set (ComplexModel n)) : ℝ≥0∞ :=
  volume0 n ((complexCoordinates n) ⁻¹' K)

theorem ballVolume_eq {K : Set (ComplexModel n)} (hK : MeasurableSet K) :
    ballVolume K = ENNReal.ofReal ((n.factorial : ℝ) / Real.pi ^ n) * volume K := by
  rw [ballVolume, volume0, Measure.smul_apply, smul_eq_mul,
    (complexCoordinates_measurePreserving n).measure_preimage hK.nullMeasurableSet]

theorem ballVolume_le_one (hn : 0 < n) {K : Set (ComplexModel n)}
    (hKB : K ⊆ complexUnitBall n) : ballVolume K ≤ 1 := by
  rw [← volume0_unitBall n hn, ballVolume, ← preimage_complexUnitBall]
  exact measure_mono (preimage_mono hKB)

private theorem truncation_mass (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hμ : topMeasure hu.locallyBoundedPsh univ ≤ ENNReal.ofReal m) :
    (boundedEnergy (hu.truncate (isCompact_closure_complexUnitBall n)
      (neg_lt_zero.mpr hs))).toReal ≤ s * m := by
  let hp := hu.truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr hs)
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (boundedEnergy_le_crossEnergy hn hu hp (fun _ _ => le_max_left _ _)).trans ?_
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal s ∂topMeasure hu.locallyBoundedPsh := by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (neg_le.mp (le_max_right (u x) (-s)))
    _ ≤ ENNReal.ofReal (s * m) := by
      rw [lintegral_const, ENNReal.ofReal_mul hs.le]
      exact mul_le_mul_of_nonneg_left hμ bot_le

private theorem mass_exponent (hn : 0 < n) {m : ℝ} (hm : 0 < m) (s H : ℝ) :
    let r := (m ^ (1 / (n : ℝ)))⁻¹
    H + r ^ (n+1) * (s * m) - ((n : ℝ)+1) * r * s =
      H - n * s / m ^ (1 / (n : ℝ)) := by
  have hr : (m ^ (1 / (n:ℝ))) ^ n = m := by
    rw [one_div, Real.rpow_inv_natCast_pow hm.le hn.ne']
  dsimp only
  rw [pow_succ, inv_pow, hr]
  field_simp
  ring

theorem sublevel_volume_of_mass (hn : 0 < n) (hlog : 2 ≤ n → LogBound n)
    (hΩ : Ω ≤ complexUnitBall n) (hu : IsE0 Ω u)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hμ : topMeasure hu.locallyBoundedPsh univ ≤ ENNReal.ofReal m)
    {K : Set (ComplexModel n)} (hK : MeasurableSet K) (hKΩ : K ⊆ Ω)
    (hsub : ∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, u x ≤ -s) :
    (ballVolume K).toReal ≤ Real.exp (harmonicConstant n - n * s / m ^ (1 / (n : ℝ))) := by
  obtain ⟨p, hp, hle, hpm, _⟩ := exists_subextension hn hΩ hu
  have hμp := (hpm univ).trans hμ
  rw [ae_restrict_iff' hK, ae_iff] at hsub
  obtain ⟨N, hN, hmN, hzN⟩ := exists_measurable_superset_of_null hsub
  have hmeas : MeasurableSet (K \ N) := hK.inter hmN.compl
  have heq : ballVolume K = ballVolume (K \ N) := by
    rw [ballVolume_eq hK, ballVolume_eq hmeas, measure_sdiff_null hzN]
  rw [heq]
  let S := (complexCoordinates n) ⁻¹' (K \ N)
  have hS : MeasurableSet S := hmeas.preimage (complexCoordinates n).continuous.measurable
  have hSB : S ⊆ unitBall n := by
    rw [← preimage_complexUnitBall]
    exact preimage_mono (fun _ hx => hΩ (hKΩ hx.1))
  have hSp (x) (hx : x ∈ S) : p (complexCoordinates n x) ≤ -s :=
    (hle _ (hKΩ hx.1)).trans (Classical.byContradiction fun h => hx.2 (hN (fun h' => h (h' hx.1))))
  by_cases hn1 : n = 1
  · subst n
    rw [show harmonicConstant 1 = 1 by simp [harmonicConstant], Nat.cast_one, one_div, inv_one, Real.rpow_one,
      one_mul, Real.exp_sub, div_eq_mul_inv,
      ← Real.exp_neg, ← neg_div]
    exact disc_weak hp hm hμp hS hSB hSp
  rw [← mass_exponent hn hm]
  let ht := hp.truncate (isCompact_closure_complexUnitBall n) (neg_lt_zero.mpr hs)
  have h := test_sublevel hn (hlog (by omega)) hS ht (b := s)
    (fun x _ hx => le_neg.mpr (max_le (hSp x hx) le_rfl))
    (truncation_mass hn hp hs hm hμp) ((m ^ (1 / (n : ℝ)))⁻¹) (by positivity)
  rw [Measure.restrict_apply hS, inter_eq_left.mpr hSB] at h
  exact h

end CriticalMT

