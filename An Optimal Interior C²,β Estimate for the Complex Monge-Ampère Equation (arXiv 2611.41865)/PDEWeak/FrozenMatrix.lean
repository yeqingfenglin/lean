import InteriorCMA.ClassicalMixed

/-!
# Scalar perturbations for a frozen density

The mixed trace tests allow scalar lower bounds for the determinant
root to be added, even for a singular unperturbed Hessian.
-/

set_option autoImplicit false
open InteriorCMA
open scoped ComplexOrder MatrixOrder
namespace PDEWeak

theorem det_floor_add_scalar {n : ℕ} (hn : 0 < n) {H : Herm n} (hH : H.PosSemidef)
    {g a : ℝ} (hg : 0 ≤ g) (hdet : g ^ n ≤ H.det.re) (ha : 0 < a) :
    (g+a)^n ≤ (H + a • (1 : Herm n)).det.re := by
  apply mixed_trace_definite hn (Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul ha))
    (add_nonneg hg ha.le)
  intro M hM hMdet
  have hI := det_to_mixed hn (Matrix.PosSemidef.one : (1 : Herm n).PosSemidef)
    (show (0:ℝ) ≤ 1 by norm_num) (by simp) hM hMdet
  rw [mul_one, Matrix.mul_one] at hI
  rw [mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, mul_comm _ a]
  exact add_le_add (det_to_mixed hn hH hg hdet hM hMdet) (mul_le_mul_of_nonneg_left hI ha.le)

/-- A positive lower bound on the density makes its nth root Lipschitz
as a function of the density, without requiring an upper bound. -/
theorem root_holder_bound {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, m ≤ a → m ≤ b →
      |a ^ (n:ℝ)⁻¹ - b ^ (n:ℝ)⁻¹| ≤ C * |a-b| := by
  have hp : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  refine ⟨(n:ℝ)⁻¹ * m ^ ((n:ℝ)⁻¹ - 1), by positivity, ?_⟩
  intro a b ha hb
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x ^ (n:ℝ)⁻¹)
    (f' := fun x : ℝ => (n:ℝ)⁻¹ * x ^ ((n:ℝ)⁻¹ - 1)) ?_ ?_ hb ha
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le hx).ne')).hasDerivWithinAt
  intro x hx
  have hx' : 0 < x := hm.trans_le hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hm hx (sub_nonpos.mpr hp)) (by positivity)

end PDEWeak
