import InteriorCMA.TraceIdentity
import PDEWeak.HarmonicPolynomial

/-!
# Spherical comparison for the viscosity Laplacian

A harmonic approximation to the boundary values and a strict quadratic
barrier suffice. The converse for a C² function uses the radial flux
identity, so no regularity theorem for viscosity solutions is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric MeasureTheory Set Filter Laplacian InnerProductSpace InteriorCMA
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian_norm_sq)

noncomputable section
namespace PDEWeak
variable {n : ℕ} [NeZero n] {r c : ℝ}
local notation "X" => ComplexModel n

private theorem harmonic_sphere {v : X → ℝ} (hv : ContDiff ℝ 2 v)
    (hΔ : ∀ x, Δ v x = 0) (hr : 0 < r) : sphereMean v r 0 = v 0 := by
  have h := SphereDerivative.integrate (fun _ hf => flux_average hf)
    hv (Flux.laplacian_continuous hv) hr 0
  apply sub_eq_zero.mp
  simpa [ballMean, hΔ, setAverage_eq] using h

private theorem sphere_upper {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hr : 0 < r) (h : ∀ y ∈ sphere (0:X) r, v y ≤ u y + c) :
    sphereMean v r 0 ≤ sphereMean u r 0 + c := by
  let μ := (volume : Measure X).toSphere
  let F (w : X → ℝ) (y : sphere (0:X) 1) :=
    (w (0 + r • (y:X)) + w (0 - r • (y:X))) / 2
  have hi (w : X → ℝ) (hw : Continuous w) : Integrable (F w) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold F; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have he : sphereMean v r 0 - sphereMean u r 0 = ⨍ y, F v y - F u y ∂μ := by
    change (⨍ y, F v y ∂μ) - (⨍ y, F u y ∂μ) = _
    rw [average_eq, average_eq, average_eq, integral_sub (hi v hv) (hi u hu), smul_sub]
  obtain ⟨y,hy⟩ := exists_average_le (Measure.toSphere_ne_zero _) ((hi v hv).sub (hi u hu))
  have hn : ‖r • (y:X)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp y.property, mul_one]
  have hp := h (0 + r • (y:X)) (by simpa [mem_sphere_zero_iff_norm] using hn)
  have hm := h (0 - r • (y:X)) (by simpa [mem_sphere_zero_iff_norm] using hn)
  have hb : sphereMean v r 0 - sphereMean u r 0 ≤ F v y - F u y := he.le.trans hy
  unfold F at hb
  linarith

/-- An upper contact with a harmonic function plus c times the squared
norm would contradict the strict Laplacian inequality in the open ball. -/
theorem sphere_lower_of_upper_tests {u : X → ℝ} (hu : Continuous u) (hr : 0 < r)
    (htest : ∀ x ∈ ball (0:X) r, ∀ ψ : X → ℝ, ContDiff ℝ 2 ψ →
      ψ x = u x → (∀ᶠ y in 𝓝 x, u y ≤ ψ y) → 4 * (n:ℝ) * c < Δ ψ x) :
    u 0 + c * r^2 ≤ sphereMean u r 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,hΔ,hb⟩ := harmonic_approx_sphere u hu hr (half_pos hε)
  have hav := sphere_upper hu hv.continuous hr (c := ε/2)
    (fun x hx => by linarith [(abs_le.mp (hb x hx)).1])
  rw [harmonic_sphere hv hΔ hr] at hav
  let q (x : X) := ‖x‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  let w := v + c • q
  have hw : ContDiff ℝ 2 w := hv.add (hq.const_smul c)
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:X) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ (hu.sub hw.continuous).continuousOn
  have hmax (y : X) (hy : y ∈ closedBall (0:X) r) : u y - w y ≤ u x - w x := hm hy
  rcases (mem_closedBall.mp hx).eq_or_lt with he | hi
  · have h0 := hmax 0 (mem_closedBall_self hr.le)
    have hs := (abs_le.mp (hb x (mem_sphere.mpr he))).2
    rw [dist_zero_right] at he
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,q,he,norm_zero] at h0
    linarith
  let ψ := w + (fun _ : X => u x - w x)
  have hψ : ContDiff ℝ 2 ψ := hw.add contDiff_const
  have htouch : ∀ᶠ y in 𝓝 x, u y ≤ ψ y := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr hi)] with y hy
    change u y ≤ w y + (u x - w x)
    linarith [hmax y (ball_subset_closedBall hy)]
  have ht := htest x (mem_ball.mpr hi) ψ hψ (by simp [ψ]) htouch
  have hqΔ : Δ q x = 4 * (n:ℝ) := by
    rw [laplacian_trace hq]
    simp [q,complexHessian_norm_sq,Matrix.trace_one]
  have hψΔ : Δ ψ x = 4 * (n:ℝ) * c := by
    unfold ψ
    rw [hw.contDiffAt.laplacian_add contDiffAt_const, laplacian_const]
    unfold w
    have hcq : ContDiffAt ℝ 2 (c • q) x := hq.contDiffAt.const_smul c
    rw [hv.contDiffAt.laplacian_add hcq, hΔ,
      laplacian_smul c hq.contDiffAt, hqΔ, smul_eq_mul,Pi.zero_apply]
    ring
  exact (ht.ne hψΔ.symm).elim

omit [NeZero n] in
private theorem green_small_upper {f : X → ℝ} (hf : Continuous f)
    (hb : f 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t ≤ ρ → green f t 0 ≤ c := by
  obtain ⟨ρ,hρ,hbρ⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually (gt_mem_nhds hb))
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro t ht htρ
  apply green_upper ht (radial_integrable hf 0 t)
  intro s hs
  have hi : IntegrableOn (fun y : X => f (0 + s • y)) (closedBall 0 1) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  obtain ⟨y,hy,hav⟩ := exists_setAverage_le
    (measure_closedBall_pos volume (0:X) zero_lt_one).ne' measure_closedBall_lt_top.ne hi
  have hmem := shifted_mem (x := (0:X)) hs hy
  exact hav.trans (show f (0 + s • y) < c from hbρ (closedBall_subset_ball
    (htρ.trans_lt (half_lt_self hρ)) hmem)).le

private theorem sphere_quotient {v : X → ℝ} (hv : ContDiff ℝ 2 v) (hr : 0 < r)
    (h : v 0 + c * r^2 ≤ sphereMean v r 0) :
    4 * (n:ℝ) * c ≤ green (Δ v) r 0 := by
  have hd : Module.finrank ℝ X = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  have hflux := SphereDerivative.integrate (fun _ hf => flux_average hf) hv
    (Flux.laplacian_continuous hv) hr 0
  rw [hd] at hflux
  push_cast at hflux
  have hlow : c * r^2 ≤ sphereMean v r 0 - v 0 := (le_sub_iff_add_le').mpr h
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  rw [hflux, le_div_iff₀ (by positivity)] at hlow
  unfold green
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hlow]

/-- Reverse the spherical estimate at the centre. Only an arbitrarily
small interval of positive radii is required. -/
theorem laplacian_of_sphere_lower {v : X → ℝ} (hv : ContDiff ℝ 2 v)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r : ℝ, 0 < r → r ≤ δ → v 0 + c * r^2 ≤ sphereMean v r 0) :
    4 * (n:ℝ) * c ≤ Δ v 0 := by
  by_contra! hlt
  obtain ⟨b,hb,hbc⟩ := exists_between hlt
  obtain ⟨ρ,hρ,hup⟩ := green_small_upper (Flux.laplacian_continuous hv) hb
  have ht := lt_min hδ hρ
  exact hbc.not_ge ((sphere_quotient hv ht (h _ ht (min_le_left _ _))).trans
    (hup _ ht (min_le_right _ _)))

end PDEWeak
