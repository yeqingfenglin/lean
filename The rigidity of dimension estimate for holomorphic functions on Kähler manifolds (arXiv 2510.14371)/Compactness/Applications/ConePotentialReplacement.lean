import Applications.ConePotentialEnergy
import KahlerRigidity.DivisionHarnack

/-!
# Harmonic majorants with a quantitative L² estimate

The correction has zero boundary values. Its energy does not exceed
the energy of the chosen extension of the boundary data. Dirichlet
Poincaré therefore gives a bound for the full L² norm of the majorant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))

variable {u w : X → ℝ} {Ω : Set X}

open KahlerRigidity.Liu.ParallelComplexStructure.Division

private theorem correction_nonneg {P : ℝ} (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q : EnergyTest D univ) (hq : ∀ z ∈ Ω, 0 ≤ D.laplacian q z) :
    ∀ᵐ z ∂g.volumeMeasure, 0 ≤ toL2 D Ω (weakPoisson D Ω hP₀ hP q.laplacianLp) z := by
  let W := weakPoisson D Ω hP₀ hP q.laplacianLp
  have hmax := weak_maximum hP₀ hP (0 : EnergyTest D univ)
    (M := 0) (fun _ => le_rfl) (-W) (by
      intro t ht
      unfold W
      rw [map_neg,neg_apply,weakPoisson_spec,toL2_coe,forcing_pair,forcing_pair]
      have hn : 0 ≤ ∫ z, t z * D.laplacian q z ∂g.volumeMeasure := by
        apply integral_nonneg
        intro z
        change 0 ≤ t z * D.laplacian q z
        by_cases hz : z ∈ Ω
        · exact mul_nonneg (ht z) (hq z hz)
        · rw [show t z = 0 from image_eq_zero_of_notMem_tsupport
            (fun h => hz (t.support_subset h)),zero_mul]
      have he (z : X) : D.laplacian (0 : EnergyTest D univ) z = 0 := by
        change D.laplacian (fun _ => 0) z = 0
        simpa using D.laplacian_const_mul 0 (fun _ => 1) z
      simpa only [he,mul_zero,integral_zero] using neg_nonpos.mpr hn)
  rw [map_neg] at hmax
  filter_upwards [hmax,Lp.coeFn_neg (toL2 D Ω W)] with z hz hz'
  change (0 : ℝ) + _ ≤ 0 at hz
  simpa only [hz',Pi.neg_apply,zero_add,neg_nonpos] using hz

theorem harmonic_majorant (ho : IsOpen Ω) {P : ℝ}
    (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q : EnergyTest D univ) (hq : ∀ z ∈ Ω, 0 ≤ D.laplacian q z) :
    ∃ (U : X → ℝ) (F : Lp ℝ 2 g.volumeMeasure),
      ContMDiffOn Iᵣ 𝓘(ℝ,ℝ) ∞ U Ω ∧
      (∀ z ∈ Ω, D.laplacian U z = 0) ∧ (∀ z ∈ Ω, q z ≤ U z) ∧
      U =ᵐ[g.volumeMeasure.restrict Ω] F ∧
      ‖F‖^2 ≤ 2 * ‖testToL2 D univ q‖^2 +
        2 * P * ∫ y, g.inner y (D.gradient q y) (D.gradient q y) ∂g.volumeMeasure := by
  let W := weakPoisson D Ω hP₀ hP q.laplacianLp
  obtain ⟨U,hu,he,hl⟩ := exists_smooth_weakPoisson_replacement
    (Nat.succ_pos m) ho (subset_univ Ω) hP₀ hP q
  refine ⟨U,_,hu,hl,?_,he,?_⟩
  · apply continuous_le_on (g := g) ho q.smooth.continuous.continuousOn hu.continuousOn
    filter_upwards [he,ae_restrict_of_ae (Lp.coeFn_add (testToL2 D univ q) (toL2 D Ω W)),
      ae_restrict_of_ae q.memLp.coeFn_toLp,
      ae_restrict_of_ae (correction_nonneg hP₀ hP q hq)] with z hz hz' hz'' hn
    rw [hz,hz',Pi.add_apply,show testToL2 D univ q z = q z from hz'']
    exact le_add_of_nonneg_right hn
  · have hW := (norm_toL2_sq_le_gradientEnergy hP W).trans
      (mul_le_mul_of_nonneg_left
        (weakPoisson_gradientEnergy_le (subset_univ Ω) hP₀ hP q) hP₀)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [hW,sq_nonneg (‖testToL2 D univ q‖ - ‖toL2 D Ω W‖)])

end CheegerColding.ConePotential
