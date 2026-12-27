import PDEWeak.RoughPoissonMean
import InteriorCMA.Endpoint
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Interior Hessian control for the harmonic remainder

Use the compact mean at radius 1/8. On the unit ball the mean equals
the function times the mass of the radial kernel. Two derivatives can
therefore be estimated on the kernel, using only the given local bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set Filter MeasureTheory Laplacian InteriorCMA.Poisson InteriorCMA.Annuli
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughNewton

variable {n : ℕ} {U : ℝ} {o x : ComplexModel n} {F : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

private theorem fixed_mean (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hΔ : ∀ y ∈ ball o (5/4), Δ F y = 0) (hx : x ∈ ball o 1) :
    approx n (1/8) F x = F x * ∫ y : X, rho n y := by
  have hs : (0:ℝ) < 1/8 := by norm_num
  have htest (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ ball x (2*(1/8))) :
      (∫ y, F y * Δ φ y) = 0 := by
    have hcφ : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) ((subset_tsupport φ).trans (ht.trans ball_subset_closedBall))
    have he := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume)
      (hc.toSchwartzMap hf) (hcφ.toSchwartzMap hφ)
    simp only [SchwartzMap.laplacian_apply] at he
    change (∫ y, F y * Δ φ y) = ∫ y, Δ F y * φ y at he
    rw [he]
    have hz (y : X) : Δ F y * φ y = 0 := by
      by_cases hy : φ y = 0
      · rw [hy,mul_zero]
      have hy' := ht (subset_tsupport φ hy)
      rw [hΔ _ (mem_ball.mpr (by
        linarith [dist_triangle y x o,mem_ball.mp hx,mem_ball.mp hy'])),zero_mul]
    simp [hz]
  have ha := RoughPoisson.harmonic_mean hs hf.continuous.locallyIntegrable htest
  have hb : Continuous (fun z => F z * ∫ y : X, rho n y) := hf.continuous.mul continuous_const
  exact Measure.eqOn_open_of_ae_eq ha isOpen_ball
    (RoughPoisson.Mean.cont_approx n hf.continuous.locallyIntegrable hs).continuousOn
    hb.continuousOn (mem_ball_self hs)

private theorem fixed_hessian {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ y : X, ‖fderiv ℝ (fderiv ℝ (rho n)) y‖ ≤ A)
    (hf : Continuous F) (hU : ∀ z ∈ ball o (5/4), |F z| ≤ U) (hx : x ∈ ball o 1) :
    ‖fderiv ℝ (fderiv ℝ (piece (rho n) (1/8) F)) x‖ ≤ A*volume.real (ball (0:X) 1)*U := by
  have hs : (0:ℝ) < 1/8 := by norm_num
  apply ((rho_bump n).piece_hessian hs hf hA hb x 0).trans
  simp only [sub_zero]
  have h : (∫ z in ball x (1/8), |F z|) ≤ volume.real (ball x (1/8))*U := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on _ (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
    · intro z hz
      exact hU z (mem_ball.mpr (by
        linarith [dist_triangle z x o,mem_ball.mp hx,mem_ball.mp hz]))
    · exact (hf.abs.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [volume_scaling x hs] at h
  apply (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ A/(1/8)^Module.finrank ℝ X)).trans
  exact le_of_eq (by field_simp)

/-- Bound the genuine real Fréchet Hessian, uniformly over all centers. -/
theorem harmonic_hessian (hn : 2 ≤ n) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : X) (F : X → ℝ), ContDiff ℝ ∞ F →
      (∀ x ∈ ball o (5/4), Δ F x = 0) → (∀ x ∈ ball o (5/4), |F x| ≤ U) →
      ∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,ha⟩ := (rho_bump (E := X) n).exists_bound
  let c := (1/8:ℝ)^2 * ∫ y : X, rho n y
  have hc : 0 < c := mul_pos (by norm_num) (mass_pos n)
  refine ⟨A * volume.real (ball (0:X) 1) * U / c,by positivity,?_⟩
  intro o F hf hΔ hb x hx
  let φ : ContDiffBump o := ⟨5/4,2,by norm_num,by norm_num⟩
  let G (y : X) := φ y * F y
  have hg : ContDiff ℝ ∞ G := φ.contDiff.mul hf
  have hgc : HasCompactSupport G := φ.hasCompactSupport.mul_right
  have he (y : X) (hy : y ∈ ball o (5/4)) : G y = F y := by
    unfold G
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  have hgΔ (y : X) (hy : y ∈ ball o (5/4)) : Δ G y = 0 := by
    have he' : G =ᶠ[𝓝 y] F := (isOpen_ball.eventually_mem hy).mono he
    rw [(InnerProductSpace.laplacian_congr_nhds he').eq_of_nhds,hΔ y hy]
  have hgb (y : X) (hy : y ∈ ball o (5/4)) : |G y| ≤ U := by rw [he y hy]; exact hb y hy
  have hmean : piece (rho n) (1/8) G =ᶠ[𝓝 x] c • F := by
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy
    have he' := fixed_mean hg hgc hgΔ hy
    rw [he y (ball_subset_ball (by norm_num : (1:ℝ) ≤ 5/4) hy)] at he'
    rw [Pi.smul_apply,smul_eq_mul]
    unfold piece c
    unfold approx at he'
    rw [mul_assoc _ _ (F y),mul_comm _ (F y),← he']
    ring
  have h := fixed_hessian hA ha hg.continuous hgb hx
  have hsm := fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c
  rw [hmean.fderiv.fderiv_eq,fderiv_const_smul_field,hsm,Pi.smul_apply] at h
  have heq := scalar_norm c (fderiv ℝ (fderiv ℝ F) x)
  rw [Real.norm_of_nonneg hc.le] at heq
  rw [le_div_iff₀ hc,mul_comm]
  exact heq.symm.le.trans h

end PDEWeak.RoughNewton
