import CriticalMT.PaperSharp

/-!
# Sharpness of the coefficient and the power in Euclidean volume

A uniform estimate at a larger power would yield an estimate at the
critical power with any prescribed coefficient. We apply this comparison
to the smooth counterexamples from `paper_sharp`.
-/

set_option autoImplicit false

open MeasureTheory Set TopologicalSpace KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open scoped ContDiff ENNReal

namespace CriticalMT

variable {n : ℕ}

/-- Every coefficient above `paperAlpha n` fails for Euclidean volume. -/
theorem paper_sharp_euclidean (hn : 0 < n) {a : ℝ} (ha : paperAlpha n < a) (M : ℝ) :
    ∃ u : ComplexModel n → ℝ, ∃ hu : IsE0 (complexUnitBall n) u,
      (∃ z ∈ complexUnitBall n, u z ≠ 0) ∧
      (∃ W : Opens (ComplexModel n), closure (complexUnitBall n : Set (ComplexModel n)) ⊆ W ∧
        ContDiffOn ℝ ∞ u W ∧ EqOn u 0 (frontier (complexUnitBall n : Set (ComplexModel n)))) ∧
      ENNReal.ofReal M < ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp (a * |u z / paperNorm n (boundedEnergy hu)| ^
          (((n : ℝ) + 1) / n))) ∂volume := by
  let c := (n.factorial : ℝ) / Real.pi ^ n
  obtain ⟨u, hu, hne, hs, hlarge⟩ := paper_sharp hn ha (c * M)
  let f (z : ComplexModel n) := ENNReal.ofReal (Real.exp (a *
    |u z / paperNorm n (boundedEnergy hu)| ^ (((n : ℝ) + 1) / n)))
  have hmap := ((complexCoordinates_measurePreserving n).restrict_preimage
    (complexUnitBall n).isOpen.measurableSet).lintegral_comp_emb
      (complexCoordinates n).toMeasurableEquiv.measurableEmbedding f
  refine ⟨u, hu, hne, hs, ?_⟩
  by_contra! h
  apply hlarge.not_ge
  unfold domainIntegral volume0
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_mul (by unfold c; positivity)]
  exact mul_le_mul_right (hmap.trans_le h) _

private theorem power_exponent_le {p r a b : ℝ} (hp : 0 < p) (hr : p < r)
    (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    a * |x| ^ p ≤ a * ((a / b) ^ (r-p)⁻¹) ^ p + b * |x| ^ r := by
  let K := (a/b) ^ (r-p)⁻¹
  by_cases h : |x| ≤ K
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) h hp.le) ha.le) (by positivity)
  have hK : 0 < K := by unfold K; positivity
  have hk : K ^ (r-p) = a/b := by
    unfold K
    rw [← Real.rpow_mul (div_pos ha hb).le, inv_mul_cancel₀ (sub_pos.mpr hr).ne', Real.rpow_one]
  have hcmp : a/b ≤ |x| ^ (r-p) :=
    hk ▸ Real.rpow_le_rpow hK.le (le_of_not_ge h) (sub_pos.mpr hr).le
  have hx := hK.trans (lt_of_not_ge h)
  exact le_add_of_nonneg_of_le (by positivity) (calc
    _ ≤ b * |x| ^ (r-p) * |x| ^ p := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_comm]
      exact (div_le_iff₀ hb).mp hcmp
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel])

/-- Every strictly larger power fails even at an arbitrarily small
positive coefficient and on smooth potentials of the unit ball. -/
theorem paper_power_sharp (hn : 0 < n) {r a : ℝ} (hr : ((n : ℝ) + 1) / n < r)
    (ha : 0 < a) (M : ℝ) :
    ∃ u : ComplexModel n → ℝ, ∃ hu : IsE0 (complexUnitBall n) u,
      (∃ z ∈ complexUnitBall n, u z ≠ 0) ∧
      (∃ W : Opens (ComplexModel n), closure (complexUnitBall n : Set (ComplexModel n)) ⊆ W ∧
        ContDiffOn ℝ ∞ u W ∧ EqOn u 0 (frontier (complexUnitBall n : Set (ComplexModel n)))) ∧
      ENNReal.ofReal M < ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp (a * |u z / paperNorm n (boundedEnergy hu)| ^ r)) ∂volume := by
  let p := ((n : ℝ) + 1) / n
  let A := paperAlpha n + 1
  have hp : 0 < p := by unfold p; positivity
  have hA : 0 < A := by unfold A paperAlpha; positivity
  let K := A * ((A / a) ^ (r-p)⁻¹) ^ p
  obtain ⟨u, hu, hne, hs, hlarge⟩ := paper_sharp_euclidean hn
    (show paperAlpha n < A from lt_add_of_pos_right _ zero_lt_one) (Real.exp K * M)
  let v (z) := u z / paperNorm n (boundedEnergy hu)
  refine ⟨u, hu, hne, hs, ?_⟩
  by_contra! h
  apply hlarge.not_ge
  calc
    _ ≤ ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)),
        ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (a * |v z| ^ r)) ∂volume := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (power_exponent_le hp hr hA ha (v z)))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right h _

end CriticalMT
