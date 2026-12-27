import InteriorCMA.RadialFlux
import InteriorCMA.FluxKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalized flux formula on a Euclidean ball

The polar integration and boundary limit adapt the SphereFlux and
BallGreen arguments in HongyuChern/KE-ball-symmetry-lean (Apache-2.0)
to the Fréchet derivative on a general finite-dimensional real inner
product space. The Laplacian is Mathlib's real Laplacian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric Laplacian
open scoped ContDiff Topology ENNReal
noncomputable section
namespace InteriorCMA

namespace Flux

theorem integral_volumeIoiPow (d : ℕ) (f : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), f r.1 ∂Measure.volumeIoiPow d) =
      ∫ r in Ioi (0 : ℝ), r ^ d * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ d) • f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change Real.toNNReal (r ^ d) • f r = r ^ d * f r
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const d).real_toNNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Polar coordinates followed by Fubini, with the polar surface measure
and the Lebesgue measure on the radial parameter. -/
theorem integral_polar {u : E → ℝ} (hi : Integrable u volume) :
    (∫ y, u y) = ∫ r in Ioi (0:ℝ), r ^ (Module.finrank ℝ E-1) *
      ∫ θ : sphere (0:E) 1, u (r • (θ:E)) ∂(volume : Measure E).toSphere := by
  let T := homeomorphUnitSphereProd E
  let G (z : sphere (0:E) 1 × Ioi (0:ℝ)) := u ((T.symm z : E))
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h : Integrable G ((volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
    rw [← hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hc : IntegrableOn u ({0}ᶜ : Set E) volume := hi.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (by measurability)] at hc
    simpa only [G,T,Function.comp_def,Homeomorph.symm_apply_apply] using hc
  have he := hp.integral_comp (Homeomorph.measurableEmbedding _) G
  have eq : (∫ y, u y) = ∫ z, G z ∂(volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by
    rw [← he]
    simp only [G,T,Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl u,restrict_compl_singleton]
  rw [eq,integral_prod_symm G h]
  exact integral_volumeIoiPow (Module.finrank ℝ E-1)
    (fun r => ∫ θ : sphere (0:E) 1, u (r • (θ:E)) ∂(volume : Measure E).toSphere)

variable {f : E → ℝ}

/-- Integral of the radial derivative over the unit sphere. -/
def radial (f : E → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : sphere (0:E) 1, fderiv ℝ f (r • (θ:E)) (θ:E) ∂(volume : Measure E).toSphere

omit [Nontrivial E] in
theorem radial_continuous (hf : ContDiff ℝ 2 f) : Continuous (radial f) := by
  let F (r : ℝ) (θ : sphere (0:E) 1) := fderiv ℝ f (r • (θ:E)) (θ:E)
  have hh := hf.continuous_fderiv (by norm_num)
  have hc : Continuous F.uncurry :=
    (hh.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (f := F)
    (μ := (volume : Measure E).toSphere) hc (s := univ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem laplacian_continuous (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  exact (hf.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _

theorem radial_kernel (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x : E, -2 * deriv (ballCutoffProfile ε) (‖x‖ ^ 2) * fderiv ℝ f x x) =
      ∫ r in Icc (0 : ℝ) 2,
        ballBoundaryKernel ε r * (r ^ (Module.finrank ℝ E-1) * radial f r) := by
  have hi : Integrable (fun x : E =>
      -2 * deriv (ballCutoffProfile ε) (‖x‖ ^ 2) * fderiv ℝ f x x) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul
        (((ballCutoffProfile_contDiff ε).continuous_deriv (by simp)).comp
          (continuous_norm.pow 2))).mul
        ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_id)
    · exact (ballCutoff_deriv_hasCompactSupport (E := E) hε).mul_left.mul_right
  rw [integral_polar hi]
  have hinner (r : ℝ) :
      (∫ θ : sphere (0:E) 1,
        -2 * deriv (ballCutoffProfile ε) (‖r • (θ:E)‖ ^ 2) *
          fderiv ℝ f (r • (θ:E)) (r • (θ:E)) ∂(volume : Measure E).toSphere) =
      ballBoundaryKernel ε r * radial f r := by
    rw [radial, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with θ
    have hnorm : ‖(θ:E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    rw [norm_smul, Real.norm_eq_abs, hnorm, mul_one, sq_abs,
      map_smul, smul_eq_mul, ballBoundaryKernel_eq]
    ring
  simp_rw [hinner, mul_left_comm (_ ^ (Module.finrank ℝ E-1)) (ballBoundaryKernel ε _)]
  calc
    _ = ∫ r in Ioc (0 : ℝ) 2,
        ballBoundaryKernel ε r * (r ^ (Module.finrank ℝ E-1) * radial f r) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r hr => hr.1)
      intro r hr
      have hr2 : 2 < r := lt_of_not_ge (fun hle => hr.2 ⟨hr.1, hle⟩)
      rw [ballBoundaryKernel_eq_zero_of_ge hε (by linarith), zero_mul]
    _ = _ := integral_Icc_eq_integral_Ioc.symm

omit [Nontrivial E] in
theorem kernel_limit (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k : ℕ =>
      ∫ r in Icc (0 : ℝ) 2, ballBoundaryKernel (1 / ((k : ℝ) + 1)) r *
        (r ^ (Module.finrank ℝ E-1) * radial f r))
      atTop (𝓝 (∫ θ : sphere (0:E) 1,
        fderiv ℝ f (θ:E) (θ:E) ∂(volume : Measure E).toSphere)) := by
  have hc : Continuous (fun r : ℝ => r ^ (Module.finrank ℝ E-1) * radial f r) :=
    (continuous_id.pow _).mul (radial_continuous hf)
  have h := tendsto_integral_ballBoundaryKernel
    (hc.continuousOn.integrableOn_compact isCompact_Icc) hc.continuousWithinAt
  simpa only [one_pow,one_mul,radial,one_smul] using h

end Flux

open Flux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Green's identity with the actual unnormalized surface measure. -/
theorem flux_integral {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x in closedBall (0:E) 1, Δ f x) =
      ∫ θ : sphere (0:E) 1, fderiv ℝ f (θ:E) (θ:E) ∂(volume : Measure E).toSphere := by
  have hleft := tendsto_integral_ballCutoff_of_integrableOn (R := 2) (by norm_num)
    ((laplacian_continuous hf).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) 2))
  have hright := kernel_limit hf
  have heq (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1) :
      (∫ x : E, ballCutoffProfile ε (‖x‖^2) * Δ f x) =
        ∫ r in Icc (0 : ℝ) 2,
          ballBoundaryKernel ε r * (r ^ (Module.finrank ℝ E-1) * radial f r) := by
    have hχ : ContDiff ℝ 1 (ballCutoffProfile ε) :=
      (ballCutoffProfile_contDiff ε).of_le (by simp)
    exact (radial_ibp hf hχ (ballCutoff_hasCompactSupport hε)).trans (radial_kernel hf hε hle)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [] with k
  exact (heq _ (by positivity) (by
    apply (div_le_one (by positivity : 0 < (k:ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k])).symm

/-- Dividing the boundary flux identity by the volume of the unit ball
converts the surface integral to the real dimension times its average. -/
theorem flux_average {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (⨍ x in closedBall (0:E) 1, Δ f x) =
      (Module.finrank ℝ E : ℝ) *
        ⨍ θ : sphere (0:E) 1, fderiv ℝ f (θ:E) (θ:E) ∂(volume : Measure E).toSphere := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [setAverage_eq,average_eq,smul_eq_mul,smul_eq_mul,flux_integral hf,
    Measure.toSphere_real_apply_univ,Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

end InteriorCMA
