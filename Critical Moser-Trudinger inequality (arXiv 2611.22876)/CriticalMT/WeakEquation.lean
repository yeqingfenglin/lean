import CriticalMT.WeakBounded
import CriticalMT.WeakSmooth

/-!
# The normalized finite-energy mean field equation

All measures in the equation are on the complex ball with ordinary
Euclidean volume. The factor (2π)ⁿ converts the Bedford–Taylor convention
for the Monge–Ampère measure to the mass parameter of the paper.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → EReal}

/-- Partition function with respect to Euclidean volume on the complex ball. -/
def Z (u : ComplexModel n → EReal) :=
  (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)), EReal.exp (-u z)).toReal

/-- The unnormalized integral is finite in every positive dimension. -/
theorem Z_lt_top (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) :
    (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)), EReal.exp (-u z)) < ⊤ := by
  have hf : meanExp u < ⊤ := by
    by_cases h : n = 1
    · subst n
      exact (disc_log_bound hu).1
    exact (log_endpoint (by omega) hu).1
  unfold meanExp at hf
  exact ENNReal.lt_top_of_mul_ne_top_right hf.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem Z_pos (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) : 0 < Z u := by
  have hp : 0 < meanExp u := by
    rw [meanExp_eq]
    exact zero_lt_one.trans_le (exponentialIntegral_ge_one hn hu zero_le_one)
  apply ENNReal.toReal_pos _ (Z_lt_top hn hu).ne
  intro he
  rw [meanExp,he,mul_zero] at hp
  exact lt_irrefl _ hp

/-- A solution in the finite-energy class with prescribed mass Λ. -/
structure Solution (Λ : ℝ) (u : ComplexModel n → EReal) : Prop where
  positive : 0 < Λ
  mem : IsE1 (complexUnitBall n) u
  equation : domainMA mem = rhs u (Λ / (2 * Real.pi)^n / Z u)

theorem Solution.coeff_pos (hn : 0 < n) (h : Solution Λ u) :
    0 < Λ / (2 * Real.pi)^n / Z u :=
  div_pos (div_pos h.positive (by positivity)) (Z_pos hn h.mem)

/-- The actual measure of the open ball in the Bedford–Taylor convention. -/
theorem Solution.mass_measure_eq (hn : 0 < n) (h : Solution Λ u) :
    domainMA h.mem (complexUnitBall n : Set (ComplexModel n)) =
      ENNReal.ofReal (Λ / (2 * Real.pi)^n) := by
  have he : (∫⁻ z in (complexUnitBall n : Set (ComplexModel n)), EReal.exp (-u z)) =
      ENNReal.ofReal (Z u) := (ENNReal.ofReal_toReal (Z_lt_top hn h.mem).ne).symm
  rw [h.equation, rhs, withDensity_apply _ (complexUnitBall n).isOpen.measurableSet,
    Measure.restrict_restrict_of_subset Subset.rfl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    he, ← ENNReal.ofReal_mul (h.coeff_pos hn).le, div_mul_cancel₀ _ (Z_pos hn h.mem).ne']

/-- The mass in the paper's normalization is exactly Λ. -/
theorem Solution.mass_eq (hn : 0 < n) (h : Solution Λ u) :
    (2 * Real.pi)^n * (domainMA h.mem (complexUnitBall n : Set (ComplexModel n))).toReal = Λ := by
  rw [h.mass_measure_eq hn, ENNReal.toReal_ofReal (div_nonneg h.positive.le (by positivity)),
    mul_div_cancel₀ _ (by positivity)]

theorem Solution.total_mass_eq (hn : 0 < n) (h : Solution Λ u) :
    domainMA h.mem univ = ENNReal.ofReal (Λ / (2 * Real.pi)^n) := by
  rw [← measure_add_measure_compl (complexUnitBall n).isOpen.measurableSet,
    domainMA_compl h.mem, add_zero, h.mass_measure_eq hn]

/-- Every smooth solution produces a normalized finite-energy solution. -/
theorem Solution.of_smooth (hn : 0 < n) {v : E n → ℝ} (h : MeanField.Solution Λ v) :
    Solution Λ (realModelPotential v) := by
  obtain ⟨hv,he⟩ := smooth_to_weak hn h
  exact ⟨h.1,hv,he⟩

/-- Existence at every positive mass below the critical threshold. -/
theorem explicit_solution (hn : 0 < n) (hΛ : 0 < Λ) (hlt : Λ < MeanField.criticalMass n) :
    Solution Λ (realModelPotential (radialPotential n (MeanField.parameter n Λ))) :=
  Solution.of_smooth hn (MeanField.explicit_solution hn hΛ hlt)

end CriticalMT.Weak
