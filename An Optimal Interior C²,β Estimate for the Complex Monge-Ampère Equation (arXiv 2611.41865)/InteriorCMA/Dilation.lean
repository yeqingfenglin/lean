import InteriorCMA.Results

/-!
# Exact scaling relations (4.12)
-/
set_option autoImplicit false
open Metric MeasureTheory
namespace InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rescaled potential a⁻² u(p+a x). -/
noncomputable def zoom (p : E) (a : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (a^2)⁻¹ * u (p + a • x)

theorem zoom_twice (u : E → ℝ) (p : E) (a b : ℝ) :
    zoom 0 b (zoom p a u) = zoom p (a*b) u := by
  funext x
  simp only [zoom, zero_add, smul_smul, mul_pow, mul_inv_rev, mul_assoc]

theorem zoom_derivative {u : E → ℝ} {x p : E} {a : ℝ} (ha : 0 < a)
    (hd : DifferentiableAt ℝ u (p+a • x)) :
    DifferentiableAt ℝ (zoom p a u) x ∧
    fderiv ℝ (zoom p a u) x = a⁻¹ • fderiv ℝ u (p+a • x) := by
  have hf : DifferentiableAt ℝ (fun y => u (p + a • y)) x :=
    hd.comp x (show DifferentiableAt ℝ (fun y => p + a • y) x by fun_prop)
  refine ⟨hf.const_mul _, ?_⟩
  unfold zoom
  rw [fderiv_const_mul hf, fderiv_comp_smul (f := fun z => u (p+z)),
    fderiv_comp_add_left, smul_smul, show (a^2)⁻¹*a = a⁻¹ by field_simp]

theorem zoom_mem {x : E} {a R : ℝ} (p : E) (ha : 0 < a) (hx : x ∈ ball (0:E) R) :
    p+a • x ∈ ball p (a*R) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_lt_mul_of_pos_left (by simpa using hx : ‖x‖ < R) ha

theorem GradientBound.zoom {u : E → ℝ} {p : E} {a R K α : ℝ} (ha : 0 < a)
    (h : GradientBound u (ball p (a*R)) α K) :
    GradientBound (InteriorCMA.zoom p a u) (ball 0 R) α (a^(-(1-α))*K) := by
  have hd (x : E) (hx : x ∈ ball (0:E) R) :=
    zoom_derivative ha (h.diff _ (zoom_mem p ha hx))
  refine ⟨fun x hx => (hd x hx).1, ?_⟩
  intro x hx y hy
  have hh := h.holder _ (zoom_mem p ha hx) _ (zoom_mem p ha hy)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le dist_nonneg] at hh
  rw [(hd y hy).2, (hd x hx).2, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ha).le]
  apply (mul_le_mul_of_nonneg_left hh (inv_pos.mpr ha).le).trans
  rw [show -(1-α) = α-1 by ring, Real.rpow_sub_one ha.ne']
  exact le_of_eq (by ring)

section Integral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem ballMean_zoom (u : V → ℝ) (p x : V) (a t : ℝ) :
    ballMean (zoom p a u) t x = (a^2)⁻¹ * ballMean u (a*t) (p+a • x) := by
  unfold ballMean zoom
  simp_rw [smul_add, smul_smul, ← add_assoc]
  rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem green_zoom (u : V → ℝ) (p x : V) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    green (zoom p a u) t x = (a^2)⁻¹ * green u (a*t) (p+a • x) := by
  let F (s : ℝ) := s * ballMean u s (p+a • x)
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) F a
  rw [smul_eq_mul, mul_zero] at hchange
  have he (s : ℝ) : s * ballMean (zoom p a u) s x =
      (a^3)⁻¹ * F (a*s) := by
    unfold F
    rw [ballMean_zoom]
    field_simp
  unfold green
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change 2/t^2 * ((a^3)⁻¹ * ∫ s in (0:ℝ)..t, F (a*s)) =
    (a^2)⁻¹ * (2/(a*t)^2 * ∫ s in (0:ℝ)..a*t, F s)
  rw [← hchange]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

theorem error_zoom (u : V → ℝ) (p x : V) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    error (zoom p a u) (green (zoom p a u)) t x =
      (a^2)⁻¹ * error u (green u) (a*t) (p+a • x) := by
  unfold error
  rw [green_zoom u p x ha, mul_sub]
  rfl

end Integral

end InteriorCMA
