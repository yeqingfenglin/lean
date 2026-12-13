import CriticalMT.WeakCapacity

/-!
# Layer cake comparison for the positive difference of two E₀ potentials

At positive levels the strict superlevel of the difference is a strict
comparison set for the downward translate of the upper potential.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
namespace CriticalMT.Weak

variable {n : ℕ} {v w : ComplexModel n → ℝ}

private theorem difference_layers (hw : IsE0 (complexUnitBall n) w)
    (hv : IsE0 (complexUnitBall n) v) {a : ComplexModel n → ℝ}
    (ha : IsE0 (complexUnitBall n) a) :
    (∫⁻ x, ENNReal.ofReal (v x - w x) ∂topMeasure ha.locallyBoundedPsh) =
      ∫⁻ t in Ioi (0:ℝ), topMeasure ha.locallyBoundedPsh
        {x ∈ complexUnitBall n | w x < v x + -t} := by
  let μ := topMeasure ha.locallyBoundedPsh
  let f := fun x => max (v x - w x) 0
  have hm : AEMeasurable f μ :=
    ((hv.integrable_against_topMeasure ha).aemeasurable.sub
      (hw.integrable_against_topMeasure ha).aemeasurable).max aemeasurable_const
  have hnonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => le_max_right _ _
  have hdom : ∀ᵐ x ∂μ, x ∈ complexUnitBall n := by
    rw [ae_iff]
    exact topMeasure_compl ha.locallyBoundedPsh
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      apply lintegral_congr
      intro x
      simp [f]
    _ = _ := by
      rw [lintegral_eq_lintegral_meas_lt μ hnonneg hm]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      apply measure_congr
      filter_upwards [hdom] with x hx
      apply propext
      change (t < max (v x - w x) 0) ↔ x ∈ complexUnitBall n ∧ w x < v x + -t
      rw [lt_max_iff,or_iff_left ht.not_gt,and_iff_right hx]
      constructor <;> intro h <;> linarith

/-- Integrated comparison of the two Monge–Ampère measures on the region
where the upper potential exceeds the lower one. No global order of the
two potentials is needed. -/
theorem layer_comparison (hn : 0 < n) (hw : IsE0 (complexUnitBall n) w)
    (hv : IsE0 (complexUnitBall n) v) :
    (∫⁻ x, ENNReal.ofReal (v x - w x) ∂topMeasure hv.locallyBoundedPsh) ≤
      ∫⁻ x, ENNReal.ofReal (v x - w x) ∂topMeasure hw.locallyBoundedPsh := by
  rw [difference_layers hw hv hv, difference_layers hw hv hw]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [← topMeasure_add_const hv.locallyBoundedPsh (-t)]
  apply topMeasure_comparison hw.locallyBoundedPsh
    (locallyBoundedPsh_add_const hv.locallyBoundedPsh (-t)) hw.finiteMass
  intro ε hε
  obtain ⟨K,hK,hKB,hnear⟩ := hw.exists_compact_sublevel (isCompact_closure_complexUnitBall n) hε
  refine ⟨K,hK,hKB,fun x hx => ?_⟩
  have hvx : v x ≤ 0 := nonpositive_bounded hn
    (Subset.rfl : (complexUnitBall n : Set (ComplexModel n)) ⊆ ball 0 1) hv x hx.1
  linarith [hnear x hx]

end CriticalMT.Weak
