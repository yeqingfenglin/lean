import CriticalMT.DiscGreenLevel
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Layer-cake estimate for the positive tail of the disc Green kernel -/

set_option autoImplicit false

open Filter KEBall KEBall.BrezisMerle MeasureTheory Set
open scoped ENNReal

namespace CriticalMT

/-- Integrating the superlevel area bound preserves the coefficient `π`. -/
theorem disc_green_layer {a : E 1} (ha : a ∈ unitBall 1) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ z : E 1, ENNReal.ofReal (-regularizedDiscGreen ε z a - t) ∂volume) ≤
      ENNReal.ofReal (Real.pi * Real.exp (-t)) := by
  let f := fun z : E 1 => max (-regularizedDiscGreen ε z a - t) 0
  have hf : Measurable f := by
    unfold f regularizedDiscGreen discGreenDenominator
    fun_prop
  have hn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun _ => le_max_right _ _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂volume :=
      lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_max_left _ _)
    _ = ∫⁻ s in Ioi (0 : ℝ), volume {z | s < f z} :=
      lintegral_eq_lintegral_meas_lt volume hn hf.aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi * Real.exp (-t)) *
        ENNReal.ofReal (Real.exp (-s)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change 0 < s at hs
      have h := disc_green_level ha hε (add_nonneg ht hs.le)
      rw [neg_add, Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity)] at h
      refine (measure_mono ?_).trans h
      intro z hz
      have hz' := (lt_max_iff.mp hz).resolve_right (not_lt_of_ge hs.le)
      exact (add_comm t s).trans_lt (lt_sub_iff_add_lt.mp hz')
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        integral_exp_neg_Ioi_zero, ENNReal.ofReal_one, mul_one]

end CriticalMT
