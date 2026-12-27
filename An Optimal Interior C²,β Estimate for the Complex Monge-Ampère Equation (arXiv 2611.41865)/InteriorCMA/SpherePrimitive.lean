import InteriorCMA.SphereDerivative

/-!
# Integrated radial derivative and the complex trace
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Metric Set Filter MeasureTheory Laplacian
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
noncomputable section
namespace InteriorCMA
namespace SphereDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : E → ℝ} {t : ℝ}

omit [Nontrivial E] in
private theorem even_ball (u : E → ℝ) (r : ℝ) (x : E) :
    ballMean u (-r) x = ballMean u r x := by
  let R := LinearIsometryEquiv.neg ℝ (E := E)
  let B := closedBall (0:E) 1
  have h := R.measurePreserving.setIntegral_preimage_emb
    R.toMeasurableEquiv.measurableEmbedding (fun y => u (x+r • y)) B
  have he : R ⁻¹' B = B := by ext y; simp [B,mem_closedBall]
  rw [he] at h
  simp only [ballMean,setAverage_eq,smul_eq_mul]
  exact congrArg (fun a : ℝ => (volume.real B)⁻¹ * a) (by simpa [R,neg_smul] using h)

omit [Nontrivial E] in
private theorem mean_pair (hu : Continuous u) (x : E) (s : ℝ) :
    sphereMean u s x = (mean u x s + mean u x (-s)) / 2 := by
  let μ := (volume : Measure E).toSphere
  have hi (s : ℝ) : Integrable (fun θ : sphere (0:E) 1 => u (s • (θ:E) + x)) μ :=
    (show Continuous (fun θ : sphere (0:E) 1 => u (s • (θ:E) + x)) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (θ : sphere (0:E) 1) : x - s • (θ:E) = (-s) • (θ:E) + x := by
    rw [neg_smul,add_comm,sub_eq_add_neg]
  simp only [sphereMean,mean,he,add_comm x,average_eq,smul_eq_mul,integral_div]
  rw [integral_add (hi s) (hi (-s))]
  ring

variable (flux : ∀ f : E → ℝ, ContDiff ℝ 2 f →
    (⨍ y in closedBall (0:E) 1, Δ f y) =
      (Module.finrank ℝ E : ℝ) * ⨍ θ : sphere (0:E) 1,
        fderiv ℝ f (θ:E) (θ:E) ∂(volume : Measure E).toSphere)

include flux in
theorem integrate (hu : ContDiff ℝ 2 u) (hΔ : Continuous (Δ u)) (ht : 0 < t) (x : E) :
    sphereMean u t x - u x =
      (∫ s in (0:ℝ)..t, s * ballMean (Δ u) s x) / (Module.finrank ℝ E : ℝ) := by
  let D := (Module.finrank ℝ E:ℝ)
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) t) :
      HasDerivAt (fun s => sphereMean u s x) (r * ballMean (Δ u) r x / D) r := by
    have hp := derivative flux hu x hr.1.ne'
    have hm := (derivative flux hu x (neg_ne_zero.mpr hr.1.ne')).comp r (hasDerivAt_id' r).neg
    have eq : (fun s => sphereMean u s x) =
        fun s => (mean u x s + mean u x (-s))/2 := funext (mean_pair hu.continuous x)
    rw [eq]
    have hd' : HasDerivAt (fun a => mean u x (-a))
        ((-r * ballMean (Δ u) (-r) x / D) * (-1)) r := hm
    have hp' : HasDerivAt (mean u x) (r * ballMean (Δ u) r x / D) r := hp
    have hh := (hp'.add hd').div_const (2:ℝ)
    rw [even_ball, show (r * ballMean (Δ u) r x / D +
      -r * ballMean (Δ u) r x / D * -1)/2 = r * ballMean (Δ u) r x / D by ring] at hh
    exact hh
  have ht' := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
    (sphere_mean_continuous hu.continuous x).continuousOn
    (fun r hr => (hd r hr).hasDerivWithinAt) ((radial_integrable hΔ x t).div_const D)
  have hz : sphereMean u 0 x = u x := by
    let _ : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
    simp [sphereMean,show (u x + u x)/2 = u x by ring,average_const]
  rw [hz,intervalIntegral.integral_div] at ht'
  exact ht'.symm

end SphereDerivative

theorem trace_of_flux {n : ℕ} [NeZero n] {u : ComplexModel n → ℝ}
    (hu : ContDiff ℝ 2 u) {t : ℝ} (ht : 0 < t) (z : ComplexModel n)
    (flux : ∀ f : ComplexModel n → ℝ, ContDiff ℝ 2 f →
      (⨍ y in closedBall (0:ComplexModel n) 1, Δ f y) =
        (Module.finrank ℝ (ComplexModel n) : ℝ) * ⨍ θ : sphere (0:ComplexModel n) 1,
          fderiv ℝ f (θ:ComplexModel n) (θ:ComplexModel n) ∂(volume : Measure (ComplexModel n)).toSphere)
    (hl : ∀ x, Δ u x = 4 * (complexHessian u x).trace.re) :
    sphereMean u t z - u z = t^2 / (n:ℝ) * (averageHessian u t z).trace.re := by
  let F := fun x => (complexHessian u x).trace.re
  have hF : Continuous F := by
    have hc := (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    have h := (testTrace (1 : Herm n)).continuous.comp hc
    simp only [Function.comp_def,testTrace_eq,one_mul] at h
    exact h
  have hΔ : Δ u = fun x => 4 * F x := funext hl
  have hc : Continuous (Δ u) := hΔ ▸ (continuous_const.mul hF)
  have hd : Module.finrank ℝ (ComplexModel n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  have h := mixed_commutes (1 : Herm n) hu ht z
  simp only [one_mul] at h
  have he (s : ℝ) : s * ballMean (Δ u) s z = 4 * (s * ballMean F s z) := by
    rw [hΔ]
    simp only [ballMean,setAverage_eq,smul_eq_mul,integral_const_mul]
    ring
  rw [SphereDerivative.integrate flux hu hc ht z,h,hd]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change _ = t^2 / (n:ℝ) * green F t z
  unfold green
  push_cast
  field_simp
  ring

end InteriorCMA
