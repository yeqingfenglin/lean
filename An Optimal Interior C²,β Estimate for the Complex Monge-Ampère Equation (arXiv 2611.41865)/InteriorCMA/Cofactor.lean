import InteriorCMA.Analysis

/-!
# The pointwise cofactor inequality in Section 4.2

Instead of applying arithmetic–geometric mean to the averaged matrix
again, use the determinant-one inverse test directly in the mixed trace
inequality. We only need equality of the determinant at the testing point.
-/

set_option autoImplicit false
open MeasureTheory Metric Set Matrix
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace InteriorCMA
variable {n : ℕ}

/-- The inverse trace test. It applies to a measurable Hessian field
pointwise wherever the determinant identity and positivity are valid. -/
theorem cofactor_lower (hn : 0 < n) {U H : Herm n} (hu : U.PosDef)
    {a b t L : ℝ} (ha : 0 < a) (ht : 0 < t) (hdet : U.det.re = a^n)
    (hb : a - L*t^2/(8*((n:ℝ)+1)) ≤ b)
    (hmix : ∀ A : Herm n, A.PosDef → A.det = 1 → (n:ℝ)*b ≤ (A*H).trace.re) :
    -((n:ℝ)*L/(8*((n:ℝ)+1))*a^(n-1)) ≤
      U.det.re * (U⁻¹ * (H - U)).trace.re / t^2 := by
  have hd : U.det = ((a^n : ℝ) : ℂ) := by
    rw [← hdet, hu.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  let A : Herm n := (a:ℂ) • U⁻¹
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp hu.isUnit
  have hA : A.PosDef := hu.inv.smul (show (0:ℂ) < a by exact_mod_cast ha)
  have hdA : A.det = 1 := by
    apply mul_right_cancel₀ hU.ne_zero
    unfold A
    rw [← det_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hU,
      det_smul, Fintype.card_fin, det_one, mul_one, one_mul, hd, Complex.ofReal_pow]
  have h := hmix A hA hdA
  unfold A at h
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [hdet, Matrix.mul_sub, nonsing_inv_mul _ hU, trace_sub, trace_one, Fintype.card_fin,
    Complex.sub_re, Complex.natCast_re, le_div_iff₀ (sq_pos_of_pos ht),
    show a ^ n = a^(n-1)*a by rw [← pow_succ, Nat.sub_add_cancel hn]]
  have hlow := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans h
  linear_combination a^(n-1) * hlow

/-- The complex Hessian of the normalized Green error at a C² point. -/
theorem normalized_hessian {u : ComplexModel n → ℝ} {z : ComplexModel n} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u z) (hg : ContDiffAt ℝ 2 (green u t) z) :
    complexHessian (fun x => (green u t x - u x) / t^2) z =
      (((t^2)⁻¹:ℝ) : ℂ) • (averageHessian u t z - complexHessian u z) := by
  have he : (fun x => (green u t x - u x) / t^2) =
      (t^2)⁻¹ • (green u t + (-1:ℝ) • u) := by
    ext x
    simp [div_eq_inv_mul,sub_eq_add_neg]
  have hneg : ContDiffAt ℝ 2 ((-1:ℝ) • u) z := contDiffAt_const.smul hu
  have hadd : ContDiffAt ℝ 2 (green u t + (-1:ℝ) • u) z := hg.add hneg
  rw [he, complexHessian_smul hadd, complexHessian_add hg hneg,
    complexHessian_smul hu]
  simp [averageHessian,sub_eq_add_neg]

/-- The pointwise inequality for the actual normalized difference at
classical points. No weak divergence-form statement is assumed here. -/
theorem GreenLaws.cofactor {u g : ComplexModel n → ℝ} {o z : ComplexModel n}
    (laws : GreenLaws o u g) (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hz : z ∈ ball o 1) (hu : ContDiffAt ℝ 2 u z)
    (hU : (complexHessian u z).PosDef) (hg : 0 < g z)
    (hdet : (complexHessian u z).det.re = g z ^ n)
    (hi : IntervalIntegrable (fun s => s * ballMean g s z) volume 0 t)
    (hb : ∀ s ∈ Ioo 0 t, g z - L*s^2/(4*((n:ℝ)+1)) ≤ ballMean g s z) :
    -((n:ℝ)*L/(8*((n:ℝ)+1))*(g z)^(n-1)) ≤
      (complexHessian u z).det.re * ((complexHessian u z)⁻¹ *
        complexHessian (fun x => (green u t x - u x) / t^2) z).trace.re := by
  have h : g z - L*t^2/(8*((n:ℝ)+1)) ≤ green g t z := by
    refine le_trans (le_of_eq ?_) (green_quadratic_lower ht hi
      (L := L/(4*((n:ℝ)+1))) ?_)
    · field_simp
      ring
    intro s hs
    exact le_trans (le_of_eq (by ring)) (hb s hs)
  have hh := cofactor_lower hn hU hg ht hdet h
    (laws.mixed t ht ht' z (ball_subset_closedBall hz))
  rw [normalized_hessian hu (laws.smooth t ht ht' z hz), Matrix.mul_smul, trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hh.trans_eq (by ring)

end InteriorCMA
