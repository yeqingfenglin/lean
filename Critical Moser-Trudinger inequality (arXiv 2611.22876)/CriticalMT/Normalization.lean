import KEBall.CegrellScaling
import Mathlib.Tactic.FieldSimp

/-!
# Energy normalization on a general domain

The complex Monge–Ampère operator of KE-ball uses `i∂∂̄/(2π)`. We
recover the coefficient for `i∂∂̄` and the manuscript's energy norm here.
The integration measure remains normalized to unit mass on the unit ball.
-/

set_option autoImplicit false

open MeasureTheory TopologicalSpace KEBall KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

variable {n : ℕ}

/-- The critical coefficient in the manuscript convention
`ddᶜ = i∂∂̄`, with energy divided by `n + 1`. -/
noncomputable def paperAlpha (n : ℕ) : ℝ :=
  2 * Real.pi * n / ((n : ℝ) + 1) ^ (1 / (n : ℝ))

/-- Energy norm in the manuscript convention, expressed through the
KE-ball energy.  The top-degree measure changes by `(2π)^n`. -/
noncomputable def paperNorm (n : ℕ) (e : ℝ≥0∞) : ℝ :=
  ((2 * Real.pi) ^ n * e.toReal / ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) + 1))

theorem paperNorm_pos (n : ℕ) {e : ℝ≥0∞} (he : 0 < e) (hf : e < ⊤) :
    0 < paperNorm n e := by
  have he' := ENNReal.toReal_pos he.ne' hf.ne
  unfold paperNorm
  positivity

private theorem root_rpow (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / n) = a ^ (1 / (n : ℝ)) := by
  rw [← Real.rpow_mul ha, one_div, ← mul_div_assoc,
    inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem paperNorm_rpow (hn : 0 < n) (e : ℝ≥0∞) :
    paperNorm n e ^ (((n : ℝ) + 1) / n) =
      2 * Real.pi * e.toReal ^ (1 / (n : ℝ)) / ((n : ℝ) + 1) ^ (1 / (n : ℝ)) := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hr : ((2 * Real.pi) ^ n : ℝ) ^ (1 / (n : ℝ)) = 2 * Real.pi := by
    rw [one_div, Real.pow_rpow_inv_natCast hπ hn.ne']
  rw [paperNorm, root_rpow n (by positivity), Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (pow_nonneg hπ _) ENNReal.toReal_nonneg, hr]

private theorem paper_exponent (hn : 0 < n) {e : ℝ≥0∞} (he : 0 < e) (hf : e < ⊤)
    (x : ℝ) :
    paperAlpha n * |x / paperNorm n e| ^ (((n : ℝ) + 1) / n) =
      (n : ℝ) * |(e.toReal ^ (1 / ((n : ℝ) + 1)))⁻¹ * x| ^ (((n : ℝ) + 1) / n) := by
  have he' := ENNReal.toReal_pos he.ne' hf.ne
  have hp : 0 < e.toReal ^ (1 / ((n : ℝ) + 1)) := by positivity
  rw [abs_div, abs_of_pos (paperNorm_pos n he hf),
    Real.div_rpow (abs_nonneg _) (paperNorm_pos n he hf).le, paperNorm_rpow hn,
    abs_mul, abs_of_pos (inv_pos.mpr hp), Real.mul_rpow (inv_pos.mpr hp).le (abs_nonneg x),
    Real.inv_rpow hp.le, root_rpow n he'.le, paperAlpha]
  field_simp

private theorem energy_scale_eq_one (n : ℕ) {e : ℝ≥0∞} (he : 0 < e) (hf : e < ⊤) :
    ENNReal.ofReal ((e.toReal ^ (1 / ((n : ℝ)+1)))⁻¹ ^ (n+1)) * e = 1 := by
  have hp := ENNReal.toReal_pos he.ne' hf.ne
  have hr : (e.toReal ^ (1 / ((n : ℝ)+1))) ^ (n+1) = e.toReal := by
    simpa only [Nat.cast_succ, one_div] using
      Real.rpow_inv_natCast_pow hp.le (Nat.succ_ne_zero n)
  rw [inv_pow, hr, ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal hf.ne,
    ENNReal.inv_mul_cancel he.ne' hf.ne]

/-- The power-exponential integral over the given domain, using the same
normalized Lebesgue measure as `criticalIntegral` on the unit ball. -/
noncomputable def domainIntegral (Ω : Opens (ComplexModel n)) (a : ℝ)
    (u : ComplexModel n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in (complexCoordinates n) ⁻¹' (Ω : Set (ComplexModel n)),
    ENNReal.ofReal (Real.exp (a * |u (complexCoordinates n x)| ^ (((n : ℝ) + 1) / n))) ∂volume0 n

private theorem normalized_domainIntegral_le_of_scale (hn : 0 < n)
    {Ω : Opens (ComplexModel n)} {C : ℝ} {u : ComplexModel n → ℝ}
    (hu : IsE0 Ω u) (he : 0 < boundedEnergy hu)
    (hbound : ∀ c : ℝ, ∀ hc : 0 < c, boundedEnergy (hu.const_mul hc) ≤ 1 →
      domainIntegral Ω (n : ℝ) (fun x => c * u x) ≤ ENNReal.ofReal C) :
    domainIntegral Ω (paperAlpha n) (fun x => u x / paperNorm n (boundedEnergy hu)) ≤
      ENNReal.ofReal C := by
  have hf := boundedEnergy_lt_top hu
  have hp := ENNReal.toReal_pos he.ne' hf.ne
  let c := ((boundedEnergy hu).toReal ^ (1 / ((n : ℝ) + 1)))⁻¹
  have hc₀ : 0 < c := by unfold c; positivity
  have hE : boundedEnergy (hu.const_mul hc₀) = 1 :=
    (boundedEnergy_const_mul hu hc₀).trans (energy_scale_eq_one n he hf)
  have h := hbound c hc₀ hE.le
  unfold domainIntegral at h ⊢
  simp_rw [paper_exponent hn he hf]
  exact h

/-- Restore the manuscript coefficient and energy norm. The input bound
is only needed on the unit energy sublevel in the KE-ball normalization. -/
theorem normalized_domainIntegral_le (hn : 0 < n) {Ω : Opens (ComplexModel n)} {C : ℝ}
    (hbound : ∀ {u : ComplexModel n → ℝ} (hu : IsE0 Ω u),
      ContinuousOn u Ω → boundedEnergy hu ≤ 1 →
      domainIntegral Ω (n : ℝ) u ≤ ENNReal.ofReal C)
    {u : ComplexModel n → ℝ} (hu : IsE0 Ω u) (hc : ContinuousOn u Ω)
    (he : 0 < boundedEnergy hu) :
    domainIntegral Ω (paperAlpha n) (fun x => u x / paperNorm n (boundedEnergy hu)) ≤
      ENNReal.ofReal C := by
  exact normalized_domainIntegral_le_of_scale hn hu he
    (fun _ hc₀ => hbound (hu.const_mul hc₀) (continuousOn_const.mul hc))

/-- The same change of normalization for a bound on the entire bounded
Cegrell class, without a continuity hypothesis. -/
theorem normalized_domainIntegral_le' (hn : 0 < n) {Ω : Opens (ComplexModel n)} {C : ℝ}
    (hbound : ∀ {u : ComplexModel n → ℝ} (hu : IsE0 Ω u),
      boundedEnergy hu ≤ 1 →
      domainIntegral Ω (n : ℝ) u ≤ ENNReal.ofReal C)
    {u : ComplexModel n → ℝ} (hu : IsE0 Ω u)
    (he : 0 < boundedEnergy hu) :
    domainIntegral Ω (paperAlpha n) (fun x => u x / paperNorm n (boundedEnergy hu)) ≤
      ENNReal.ofReal C := by
  exact normalized_domainIntegral_le_of_scale hn hu he
    (fun _ hc₀ => hbound (hu.const_mul hc₀))

end CriticalMT
