import CheegerColding.RadialWeakScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time dependence in the radial distortion

The model coefficient after dividing out the Euclidean and exponential
factors is decreasing. Consequently the exponential correction tends to
one as the contraction time tends to one, also at fixed curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT.RiemannianMetric

theorem antitone_corrected_model {k : ℝ} (hk : 0 ≤ k) :
    AntitoneOn (fun t : ℝ => modelS (k^2) t / (t*Real.exp (k*t))) (Ioi 0) := by
  let f := fun t : ℝ => modelS (k^2) t / (t*Real.exp (k*t))
  have hd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    have h₁ := hasDerivAt_modelS (sq_nonneg k) t
    have h₂ := (hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul k).exp)
    have h := h₁.div h₂ (by change t * Real.exp (k*t) ≠ 0; positivity)
    refine ⟨h.differentiableAt,?_⟩
    change deriv (fun t : ℝ => modelS (k^2) t / (t*Real.exp (k*t))) t ≤ 0
    apply h.deriv.trans_le
    simp only [Pi.mul_apply]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have ha := mul_le_mul_of_nonneg_right (modelS_log_deriv_bound hk ht le_rfl)
      (mul_pos ht (Real.exp_pos (k*t))).le
    have hh : (t⁻¹ + k) * modelS (k^2) t * (t * Real.exp (k*t)) =
        modelS (k^2) t * Real.exp (k*t) + k*modelS (k^2) t*t*Real.exp (k*t) := by
      field_simp
    rw [hh] at ha
    linarith only [ha]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).2

theorem model_contraction {k t a R : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (hR : t ≤ R)
    (ha : 0 < a) (ha₁ : a ≤ 1) :
    a * modelS (k^2) t ≤ modelS (k^2) (a*t) * Real.exp (k*(1-a)*R) := by
  have h := antitone_corrected_model hk (mem_Ioi.mpr (mul_pos ha ht))
    (mem_Ioi.mpr ht) (mul_le_of_le_one_left ht.le ha₁)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h' : a * modelS (k^2) t ≤ modelS (k^2) (a*t) * Real.exp (k*(1-a)*t) := by
    apply le_of_mul_le_mul_right _ (mul_pos ht (Real.exp_pos (k*(a*t))))
    rw [mul_mul_mul_comm (modelS _ _) (Real.exp _) t,← Real.exp_add,
      show k*(1-a)*t + k*(a*t) = k*t by ring]
    linarith only [h]
  exact h'.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR (mul_nonneg hk (sub_nonneg.mpr ha₁))))
    (modelS_nonneg (sq_nonneg k) (mul_pos ha ht).le))

end CheegerColding
