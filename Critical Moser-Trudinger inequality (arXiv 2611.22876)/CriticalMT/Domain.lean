import CriticalMT.Ball
import CriticalMT.Normalization
import CriticalMT.TruncationBounded

/-! # Subextension to the unit ball and the estimate on subdomains -/

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace KEBall KEBall.BedfordTaylor KEBall.Cegrell
open KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u : ComplexModel n → ℝ}

theorem domain_le_ball (hn : 0 < n) (hΩ : Ω ≤ complexUnitBall n) (hu : IsE0 Ω u)
    {v : ComplexModel n → ℝ} (_hv : IsE0 (complexUnitBall n) v)
    (hle : ∀ x ∈ Ω, v x ≤ u x) :
    domainIntegral Ω (n:ℝ) u ≤ criticalIntegral (n:ℝ) (fun x => (v x : EReal)) := by
  let S := (complexCoordinates n) ⁻¹' (Ω : Set (ComplexModel n))
  have hS : MeasurableSet S := Ω.isOpen.measurableSet.preimage (complexCoordinates n).continuous.measurable
  have hSB : S ⊆ unitBall n := by
    rw [← preimage_complexUnitBall]
    exact preimage_mono hΩ
  have hnu := nonpositive_subdomain hn hΩ hu
  unfold domainIntegral criticalIntegral
  refine le_trans ?_ (lintegral_mono_set (μ := volume0 n) hSB)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  change complexCoordinates n x ∈ Ω at hx
  have h₁ := hnu _ hx
  have h₂ := hle _ hx
  have h₃ := neg_nonneg.mpr (h₂.trans h₁)
  have hq : 0 ≤ ((n:ℝ)+1)/n := by positivity
  have hp := Real.rpow_nonneg h₃ (((n:ℝ)+1)/n)
  rw [abs_of_nonpos h₁, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.ofReal_rpow_of_nonneg h₃ hq, EReal.coe_ennreal_ofReal,
    max_eq_left (by exact_mod_cast hp), ← EReal.coe_mul, EReal.exp_coe]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (neg_nonneg.mpr h₁) (neg_le_neg h₂) hq) (Nat.cast_nonneg _)))

/-- The measure is normalized by the *ambient* unit ball, even when the
domain is small or disconnected. -/
theorem domain_of_ball (hn : 0 < n) {C : ℝ}
    (hball : ∀ {v : ComplexModel n → EReal} (hv : IsE1 (complexUnitBall n) v), energy hv ≤ 1 →
      criticalIntegral (n:ℝ) v ≤ ENNReal.ofReal C)
    (hΩ : Ω ≤ complexUnitBall n) (hu : IsE0 Ω u)
    (hE : boundedEnergy hu ≤ 1) :
    domainIntegral Ω (n:ℝ) u ≤ ENNReal.ofReal C := by
  obtain ⟨v, hv, hle, _, he⟩ := exists_subextension hn hΩ hu
  refine (domain_le_ball hn hΩ hu hv hle).trans (hball hv.isE1 ?_)
  rw [energy_eq_boundedEnergy hn hv]
  exact he.trans hE

end CriticalMT
