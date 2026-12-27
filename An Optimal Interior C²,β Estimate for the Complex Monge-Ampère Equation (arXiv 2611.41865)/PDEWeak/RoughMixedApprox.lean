import PshLines.MollifierApproximation
import PDEWeak.BedfordTaylor

/-! # Bounded smooth positive approximation of a measurable density -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open Filter Metric Set MeasureTheory PshLines
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak.RoughMixed
variable {n : ℕ}
local notation "X" => ComplexModel n

theorem smooth_approx {g : X → ℝ} {B : ℝ} (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 B) :
    ∃ h : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) ∧ (∀ j x, h j x ∈ Ioc 0 (B+1)) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => h j x) atTop (𝓝 (g x)) := by
  have hB := (hb 0).1.trans (hb 0).2
  have ha : ∀ᵐ x ∂volume, |g x| ≤ B :=
    Eventually.of_forall (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hi : LocallyIntegrable g volume := by
    apply (locallyIntegrable_const B).mono hg.aestronglyMeasurable
    simpa only [Real.norm_eq_abs,abs_of_nonneg hB] using ha
  let φ (j : ℕ) := shrinkingBump (E := X) 1 one_pos j
  refine ⟨fun j x => mollify volume g (φ j) x + (1/2:ℝ)^j,
    fun j => (contDiff_mollify volume hi _).add contDiff_const, ?_, ?_⟩
  · intro j x
    have h0 : 0 ≤ mollify volume g (φ j) x :=
      integral_nonneg fun y => mul_nonneg (hb y).1 ((φ j).nonneg_normed (y-x))
    exact ⟨add_pos_of_nonneg_of_pos h0 (by positivity),add_le_add
      ((le_abs_self _).trans (abs_mollify_le_of_ae_abs_le volume hi hB ha _ _))
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  filter_upwards [ae_tendsto_mollify volume hi 1 one_pos] with x hx
  simpa only [add_zero] using hx.add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num))

end PDEWeak.RoughMixed
