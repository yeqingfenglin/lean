import CriticalMT.Definitions
import CriticalMT.SharpReduction
import KEBall.CegrellSmoothFunctional

/-!
# Sharpness of the critical power-exponential coefficient

We apply Young duality to the smooth radial logarithmic counterexamples
from KE-ball. The KE-ball volume and Monge–Ampère conventions are used
throughout.
-/

set_option autoImplicit false

open Filter MeasureTheory Set KEBall KEBall.Cegrell KEBall.BedfordTaylor
open KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open scoped ENNReal

namespace CriticalMT

private theorem lintegral_exp_eq {n : ℕ} (u : ComplexModel n → EReal) :
    (∫⁻ x in unitBall n, EReal.exp (-u (complexCoordinates n x)) ∂volume0 n) =
      exponentialIntegral 1 u := by
  unfold exponentialIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
    MeasurableSet (unitBall n))] with x hx
  simp only [finiteEnergyWeight, if_pos hx, ENNReal.rpow_one, expNeg]

/-- The obstruction already occurs on positive multiples of the smooth,
strictly plurisubharmonic, zero-boundary radial family from KE-ball. -/
theorem smooth_supercritical_unbounded {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : (n : ℝ) < a)
    (M : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∃ hu : IsE1 (complexUnitBall n)
        (fun z => (c : EReal) * realModelPotential (testPotential n t) z),
      energy hu ≤ 1 ∧ ENNReal.ofReal M <
        criticalIntegral a (fun z => (c : EReal) * realModelPotential (testPotential n t) z) := by
  have hn₀ : 0 < n := by omega
  have ha₀ : 0 < a := lt_trans (by positivity) ha
  have hc : dualCoefficient n a < energyCoefficient n := dualCoefficient_lt hn₀ ha
  obtain ⟨t, ht, hcounter⟩ :=
    exists_test_violating_bound hn hc (dualCoefficient n a + Real.log (max 1 M))
  let v := testPotential n t
  let u := realModelPotential v
  have hv : SmoothNear (closedUnitBall n) v := (testPotential_admissible hn ht.1 ht.2).1
  have hE0 := testPotential_isE0 hn ht.1 ht.2
  have hu : IsE1 (complexUnitBall n) u := hE0.isE1
  have hnp : ∀ᵐ x ∂(volume0 n).restrict (unitBall n), u (complexCoordinates n x) ≤ 0 := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall n))] with x hx
    apply hu.nonpositive_unitBall hn₀
    change x ∈ (complexCoordinates n) ⁻¹' (complexUnitBall n : Set (ComplexModel n))
    rwa [preimage_complexUnitBall]
  have hfinite : exponentialIntegral 1 u < ⊤ := by
    rw [exponentialIntegral_realModelPotential hn₀ hv 1]
    exact ENNReal.ofReal_lt_top
  have hpos : 0 < (∫⁻ x in unitBall n, EReal.exp (-u (complexCoordinates n x)) ∂volume0 n).toReal :=
    by
      rw [lintegral_exp_eq]
      exact ENNReal.toReal_pos
        (zero_lt_one.trans_le (exponentialIntegral_ge_one hn₀ hu zero_le_one)).ne' hfinite.ne
  have hlog : dualCoefficient n a * (energy hu).toReal +
      (dualCoefficient n a + Real.log (max 1 M)) <
      Real.log (∫⁻ x in unitBall n, EReal.exp (-u (complexCoordinates n x)) ∂volume0 n).toReal := by
    rw [lintegral_exp_eq, exponentialIntegral_realModelPotential hn₀ hv 1,
      energy_realModelPotential hn₀ hv hE0]
    simp only [normalizingIntegral, neg_mul, one_mul]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact hcounter
  obtain ⟨c, hcp, hbound, hlarge⟩ :=
    sharp_reduction hn₀ ha₀ ((volume0 n).restrict (unitBall n))
      (fun x => u (complexCoordinates n x)) hnp (energy_lt_top hn₀ hu) M hpos hlog
  refine ⟨t, ht, c, hcp, hu.const_mul hcp, ?_, hlarge⟩
  rwa [energy_const_mul hn₀ hu hcp]

/-- No finite bound on the unit-energy class exists at any coefficient
strictly larger than the normalized critical coefficient `n`. -/
theorem supercritical_unbounded {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : (n : ℝ) < a) (M : ℝ) :
    ∃ u : ComplexModel n → EReal, ∃ hu : IsE1 (complexUnitBall n) u,
      energy hu ≤ 1 ∧ ENNReal.ofReal M < criticalIntegral a u := by
  obtain ⟨t, _, c, _, hu, hbound, hlarge⟩ := smooth_supercritical_unbounded hn ha M
  exact ⟨_, hu, hbound, hlarge⟩

end CriticalMT
