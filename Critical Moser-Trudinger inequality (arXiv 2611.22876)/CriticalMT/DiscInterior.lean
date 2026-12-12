import KEBall.BedfordTaylorOrderedMollification
import KEBall.BedfordTaylorLocallyBoundedMonotone
import KEBall.BedfordTaylorCompactDifference

/-!
# Interior regularization with mass control

The uniform mass bound on the approximants is local to the chosen compact
set. A smooth cutoff controls that mass by weak convergence. The cutoff
argument uses the test functions of KE-ball-symmetry-lean (Apache 2.0).
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace CriticalMT

open KEBall.BedfordTaylor PshLines
open PshLines.FirstPass PshLines.FirstPass.MongeAmpere
open PshLines.Regularization.HolomorphicPullback

theorem interior_mass_approximation {n : ℕ} {Ω V : Opens (ComplexModel n)}
    {u : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hrel : RelativelyCompactIn V Ω)
    {K : Set (ComplexModel n)} (hK : IsCompact K) (hKV : K ⊆ V)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hMass : topMeasure hu univ ≤ ENNReal.ofReal t) :
    ∃ (q : ℕ → ComplexModel n → ℝ) (hq : IsDecreasingApproximation V u q),
      (∀ j, ContDiff ℝ ∞ (q j)) ∧
      ∀ᶠ j in atTop, smoothMeasure V (q j) (hq.1 j) K ≤ ENNReal.ofReal (t + δ) := by
  obtain ⟨f, hf, _, _, R, hR, L, hL, hLΩ, _, hfL, _⟩ :=
    exists_order_preserving_smoothApproximation_centered hrel
  let q := f u
  have hq : IsDecreasingApproximation V u q := hf u hu
  refine ⟨q, hq, ?_, ?_⟩
  · intro j
    have hi : LocallyIntegrable (L.indicator u) volume :=
      (integrable_indicator_of_locallyIntegrableOn_isCompact
        (locallyIntegrableOn_of_plurisubharmonicOn_real hu.1) hL hLΩ).locallyIntegrable
    rw [show q j = _ from hfL u j]
    exact contDiff_translationPairing hi (explicitRadialKernel_hasCompactSupport R hR j)
      (explicitRadialKernel_contDiff R hR j)
  have hV : V ≤ Ω := subset_closure.trans hrel.2
  let huV := IsLocallyBoundedPshOn.mono hu hV
  let hqV := fun j => isLocallyBoundedPshOn_of_isSmoothPshOn (hq.1 j)
  obtain ⟨χ, hχ, hχK⟩ := exists_testFunction_one_on hK hKV
  have hEq {v : ComplexModel n → ℝ} (hv : IsLocallyBoundedPshOn V v) :
      ENNReal.ofReal (∫ x, χ x ∂topMeasure hv) =
        ∫⁻ x, ENNReal.ofReal (χ x) ∂topMeasure hv :=
    ofReal_integral_eq_lintegral_ofReal (integrable_test_topMeasure hv χ)
      (Eventually.of_forall fun x => (hχ x).1)
  have hupper : ENNReal.ofReal (∫ x, χ x ∂topMeasure huV) < ENNReal.ofReal (t + δ) := by
    rw [hEq]
    calc
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂topMeasure huV := by
        apply lintegral_mono
        exact fun x => (ENNReal.ofReal_le_ofReal (hχ x).2).trans_eq ENNReal.ofReal_one
      _ ≤ ENNReal.ofReal t := by
        rw [lintegral_one, ← topMeasure_restrict hu hV]
        exact (Measure.restrict_le_self _).trans hMass
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hδ)
  have hweak := ENNReal.tendsto_ofReal (tendsto_topMeasure_of_decreasing huV hqV
    hq.2.1 hq.2.2 χ χ.continuous χ.hasCompactSupport χ.tsupport_subset)
  filter_upwards [hweak.eventually_lt_const hupper] with j hj
  rw [← topMeasure_eq_smoothMeasure]
  refine le_trans ?_ hj.le
  rw [hEq]
  calc
    _ = ∫⁻ x in K, ENNReal.ofReal (χ x) ∂topMeasure (hqV j) := by
      rw [← Measure.restrict_apply_univ K, ← lintegral_one]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hχK hx, Pi.one_apply, ENNReal.ofReal_one]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end CriticalMT
