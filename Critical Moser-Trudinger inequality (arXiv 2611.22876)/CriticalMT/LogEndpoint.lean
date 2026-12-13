import CriticalMT.DomainMeasure

/-!
# The logarithmic ball inequality and both optimal constants for n ≥ 2

The upstream proof uses normalized volume in real coordinates. Here
all integrals are taken on the complex ball with Euclidean volume and
the integral Monge–Ampère energy of the manuscript.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {v : ComplexModel n → EReal}

def meanExp (v : ComplexModel n → EReal) :=
  ENNReal.ofReal ((n.factorial : ℝ) / Real.pi^n) *
    ∫⁻ z in (complexUnitBall n : Set (ComplexModel n)), EReal.exp (-v z) ∂volume

def paperEnergy (hv : IsE1 (complexUnitBall n) v) :=
  (2 * Real.pi)^n / ((n:ℝ)+1) * (∫⁻ z, (-v z).toENNReal ∂domainMA hv).toReal

def logCoefficient (n : ℕ) := ((2 * Real.pi * ((n:ℝ)+1))^n)⁻¹

theorem meanExp_eq (v : ComplexModel n → EReal) : meanExp v = exponentialIntegral 1 v := by
  have hmap := ((complexCoordinates_measurePreserving n).restrict_preimage
    (complexUnitBall n).isOpen.measurableSet).lintegral_comp_emb
      (complexCoordinates n).toMeasurableEquiv.measurableEmbedding (fun z => EReal.exp (-v z))
  rw [preimage_complexUnitBall] at hmap
  unfold meanExp exponentialIntegral volume0
  rw [← hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet :
      MeasurableSet (unitBall n))] with x hx
  rw [finiteEnergyWeight, if_pos hx, ENNReal.rpow_one]
  rfl

theorem paperEnergy_eq (hv : IsE1 (complexUnitBall n) v) :
    paperEnergy hv = (2 * Real.pi)^n / ((n:ℝ)+1) * (energy hv).toReal := rfl

theorem log_energy_eq (hv : IsE1 (complexUnitBall n) v) :
    logCoefficient n * paperEnergy hv = energyCoefficient n * (energy hv).toReal := by
  rw [paperEnergy_eq, logCoefficient, energyCoefficient, mul_pow (2 * Real.pi), pow_succ]
  field_simp

/-- The two constants are jointly attainable as bounds. -/
theorem log_endpoint (hn : 2 ≤ n) (hv : IsE1 (complexUnitBall n) v) :
    meanExp v < ⊤ ∧ Real.log (meanExp v).toReal ≤
      logCoefficient n * paperEnergy hv + harmonicConstant n := by
  rw [meanExp_eq, log_energy_eq]
  exact keBall_log hn hv

/-- Keeping the sharp coefficient, characterize every valid additive constant. -/
theorem log_additive_iff (hn : 2 ≤ n) (C : ℝ) :
    (∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      Real.log (meanExp u).toReal ≤ logCoefficient n * paperEnergy hu + C) ↔
      harmonicConstant n ≤ C := by
  constructor
  · intro h
    apply KEBallComparator.Targets.optimalAdditiveConstant n hn C
    intro u hu
    have h' := h u hu
    rw [meanExp_eq, log_energy_eq] at h'
    exact ⟨(keBall_log hn hu).1,h'⟩
  · intro h u hu
    exact (log_endpoint hn hu).2.trans (add_le_add_right h _)

/-- A finite additive constant exists exactly at and above the sharp
energy coefficient. There is no sign assumption on the proposed coefficient. -/
theorem log_coefficient_iff (hn : 2 ≤ n) (A : ℝ) :
    (∃ C : ℝ, ∀ (u : ComplexModel n → EReal) (hu : IsE1 (complexUnitBall n) u),
      Real.log (meanExp u).toReal ≤ A * paperEnergy hu + C) ↔
      logCoefficient n ≤ A := by
  constructor
  · rintro ⟨C,h⟩
    by_contra! ha
    let k := (2 * Real.pi)^n / ((n:ℝ)+1)
    have hk : 0 < k := by unfold k; positivity
    have he : logCoefficient n * k = KEBallComparator.criticalEnergyCoefficient n := by
      unfold logCoefficient k KEBallComparator.criticalEnergyCoefficient
      rw [mul_pow (2 * Real.pi), pow_succ]
      field_simp
    have hlt := (mul_lt_mul_of_pos_right ha hk).trans_eq he
    obtain ⟨u,hu,_,hfail⟩ := KEBallComparator.Targets.optimalEnergyCoefficient n hn _ hlt C
    have h' := h u hu
    rw [meanExp_eq, paperEnergy_eq, ← mul_assoc] at h'
    exact hfail.not_ge h'
  · intro ha
    refine ⟨harmonicConstant n,fun u hu => (log_endpoint hn hu).2.trans ?_⟩
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right ha (by unfold paperEnergy; positivity)

end CriticalMT
