import InteriorCMA.Interior

/-!
# Comparison of quadratic polynomials on overlapping balls

The linear coefficient is determined by odd differences. Four opposite
corners of a parallelogram recover the full symmetric bilinear form in
operator norm. These estimates are independent of the dimension.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric
noncomputable section
namespace PDEWeak.Campanato

abbrev Hess (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x y : E} {r K : ℝ}

/-- A quadratic polynomial in centred coordinates. -/
def poly (c : ℝ) (L : E →L[ℝ] ℝ) (H : Hess E) (z : E) : ℝ :=
  c + L z + (1/2:ℝ) * H z z

/-- A quadratic approximation with arbitrary affine part. -/
def Approx (u : E → ℝ) (x : E) (r K : ℝ) : Prop :=
  ∃ (c : ℝ) (L : E →L[ℝ] ℝ) (H : Hess E), (∀ a b, H a b = H b a) ∧
    ∀ y ∈ closedBall x r, |u y - poly c L H (y-x)| ≤ K

variable {A B : E →L[ℝ] ℝ} {P Q : Hess E} {a b : ℝ}

theorem coeff_bound (hr : 0 < r) (hK : 0 ≤ K) (hp : ∀ v w, P v w = P w v)
    (h : ∀ z, ‖z‖ ≤ r → |poly a A P z| ≤ K) :
    ‖A‖ ≤ K / r ∧ ‖P‖ ≤ 4*K / r^2 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hv' : ‖r • v‖ ≤ r := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
    have h1 := h _ hv'
    have h2 := h (-(r • v)) (by rwa [norm_neg])
    simp only [poly,map_neg,neg_apply,neg_neg,abs_le] at h1 h2
    have ht : |A (r • v)| ≤ K := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hr,mul_comm] at ht
    rwa [Real.norm_eq_abs,le_div_iff₀ hr]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  let s := r/2
  have hv' : ‖s • v‖ = r/2 := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by unfold s; positivity)]
  have hw' : ‖s • w‖ = r/2 := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by unfold s; positivity)]
  have hcorner (z : E) (hz : ‖z‖ ≤ r) :
      |poly a A P z + poly a A P (-z)| ≤ 2*K := by
    simpa only [two_mul] using (abs_add_le _ _).trans (add_le_add (h z hz)
      (h (-z) (by rwa [norm_neg])))
  have h1 := hcorner (s • v + s • w) ((norm_add_le _ _).trans (by linarith))
  have h2 := hcorner (s • v - s • w) ((norm_sub_le _ _).trans (by linarith))
  have hid : poly a A P (s • v + s • w) + poly a A P (-(s • v + s • w)) -
      (poly a A P (s • v - s • w) + poly a A P (-(s • v - s • w))) = r^2 * P v w := by
    simp only [poly, map_neg, map_add, map_sub, map_smul, neg_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul, hp w v, s]
    ring
  have ht := (abs_sub _ _).trans (add_le_add h1 h2)
  rw [hid,abs_mul,abs_of_nonneg (sq_nonneg r)] at ht
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < r^2)]
  linarith

/-- Shift the first polynomial by d before comparing it to the second.
The linear coefficient changes by the value of the Hessian on d. -/
theorem compare_coeff (hr : 0 < r) (hK : 0 ≤ K)
    (hp : ∀ v w, P v w = P w v) (hq : ∀ v w, Q v w = Q w v) (d : E)
    (h : ∀ z, ‖z‖ ≤ r → |poly a A P (d+z) - poly b B Q z| ≤ K) :
    ‖B - A - P d‖ ≤ K/r ∧ ‖Q-P‖ ≤ 4*K/r^2 := by
  have hsym (v w : E) : (Q-P) v w = (Q-P) w v := by
    simp only [sub_apply,hq v w,hp v w]
  apply coeff_bound (a := b - poly a A P d) hr hK hsym
  intro z hz
  have he : poly (b - poly a A P d) (B - A - P d) (Q - P) z =
      poly b B Q z - poly a A P (d + z) := by
    simp only [poly, map_add, sub_apply, add_apply, hp z d]
    ring
  rw [he, abs_sub_comm]
  exact h z hz

theorem eval_norm_bound (H : Hess E) (z : E) : |H z z| ≤ ‖H‖ * ‖z‖^2 := by
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact ((H z).le_opNorm z).trans (mul_le_mul_of_nonneg_right (H.le_opNorm z) (norm_nonneg _))

end PDEWeak.Campanato
