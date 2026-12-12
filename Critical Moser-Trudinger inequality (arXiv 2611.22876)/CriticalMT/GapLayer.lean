import Mathlib.MeasureTheory.Integral.Layercake

/-!
# A layer cake comparison with a common cutoff

The measure at level `t` can charge the level set. Using strict superlevels
on one side and closed superlevels on the other avoids any atom assumption.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace CriticalMT

variable {α : Type*} [MeasurableSpace α]

theorem gap_layer_comparison {μ ν : Measure α} {f χ : α → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (hfμ : Integrable f μ) (hfν : Integrable f ν)
    (hχn : ∀ x, 0 ≤ χ x) (hχμ : Integrable χ μ) (hχ : ∀ x, 0 < f x → χ x = 1)
    (hloc : ∀ t : ℝ, 0 < t → ∃ ρ : Measure α, Integrable χ ρ ∧
      (∫ x, χ x ∂ρ) = (∫ x, χ x ∂μ) ∧
      μ.restrict {x | f x < t} ≤ ρ.restrict {x | f x < t} ∧
      ν.restrict {x | t < f x} ≤ ρ.restrict {x | t < f x}) :
    (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ := by
  have hfe (σ : Measure α) : 0 ≤ᵐ[σ] f := Eventually.of_forall hfn
  rw [integral_eq_lintegral_of_nonneg_ae (hfe ν) hfν.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hfe μ) hfμ.aestronglyMeasurable]
  apply ENNReal.toReal_mono hfμ.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt ν (hfe ν) hf.aemeasurable,
    lintegral_eq_lintegral_meas_le μ (hfe μ) hf.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  obtain ⟨ρ, hχρ, heq, hlo, hhi⟩ := hloc t ht
  let H := {x | t < f x}
  let L := {x | f x < t}
  have hH : MeasurableSet H := measurableSet_lt measurable_const hf
  have hL : MeasurableSet L := measurableSet_lt hf measurable_const
  have hHL : H ⊆ Lᶜ := fun x h => not_lt.mpr (le_of_lt (show t < f x from h))
  have hLc : {x | t ≤ f x} = Lᶜ := by ext x; simp [L]
  let g := fun x => ENNReal.ofReal (χ x)
  have hcut (σ : Measure α) {S : Set α} (hS : MeasurableSet S) (hSL : S ⊆ Lᶜ) :
      (∫⁻ x in S, g x ∂σ) = σ S := by
    have h : EqOn g (fun _ => (1 : ℝ≥0∞)) S := by
      intro x hx
      simp only [g, hχ x (ht.trans_le (le_of_not_gt (hSL hx))), ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hS h, setLIntegral_one]
  have hmass (σ : Measure α) (hi : Integrable χ σ) :
      (∫⁻ x, g x ∂σ) = ENNReal.ofReal (∫ x, χ x ∂σ) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hχn)).symm
  have hfin : (∫⁻ x in L, g x ∂μ) ≠ ⊤ :=
    ((setLIntegral_le_lintegral L g).trans_lt hχμ.lintegral_lt_top).ne
  change ν H ≤ μ {x | t ≤ f x}
  rw [hLc, ← hcut ν hH hHL, ← hcut μ hL.compl (Subset.refl _)]
  apply (ENNReal.add_le_add_iff_left hfin).mp
  calc
    _ ≤ (∫⁻ x in L, g x ∂ρ) + ∫⁻ x in Lᶜ, g x ∂ρ :=
      add_le_add (lintegral_mono' hlo le_rfl)
        (lintegral_mono' (hhi.trans (Measure.restrict_mono hHL le_rfl)) le_rfl)
    _ = _ := by
      rw [lintegral_add_compl _ hL, lintegral_add_compl _ hL,
        hmass ρ hχρ, hmass μ hχμ, heq]

end CriticalMT
