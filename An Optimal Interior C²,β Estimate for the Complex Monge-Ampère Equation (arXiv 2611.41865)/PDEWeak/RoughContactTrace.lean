import PDEWeak.RoughCofactor

/-!
# Mixed trace inequalities at a point of contact

The determinant-one multiple of the inverse is an admissible mixed test.
The same test on the positive semidefinite difference at contact gives the
upper bound, including the contribution of the quadratic term.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Matrix InteriorCMA
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {P T : Herm n} {a m D t A M : ℝ}

/-- The two contact estimates use no lower bound on the determinant of
the touching Hessian beyond its positive definiteness. -/
theorem trace_sandwich (hn : 0 < n) (hP : P.PosDef) (hT : T.PosDef)
    (hm : 0 < m) (ha : m ≤ a) (hD : 0 ≤ D) (hdet : P.det.re ≤ a^n)
    (hdom : ((1+A) • P - (T + (2*M) • (1 : Herm n))).PosSemidef)
    (hmix : ∀ X : Herm n, X.PosDef → X.det = 1 → (n:ℝ) * (a-D*t^2) ≤ (X*T).trace.re) :
    (n:ℝ) - (n:ℝ)*D/m*t^2 ≤ (P⁻¹*T).trace.re ∧
      (P⁻¹*T).trace.re + 2*M*(P⁻¹).trace.re ≤ (n:ℝ)*(1+A) := by
  let c := P.det.re ^ (n:ℝ)⁻¹
  have hp := (Complex.pos_iff.mp hP.det_pos).1
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have he : c^n = P.det.re := Real.rpow_inv_natCast_pow hp.le hn.ne'
  have ha' := hm.trans_le ha
  have hl : c ≤ a := by
    have hroot := Real.rpow_le_rpow hp.le hdet (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast ha'.le hn.ne'] at hroot
  let X : Herm n := (c:ℂ) • P⁻¹
  have hX : X.PosDef := hP.inv.smul (show (0:ℂ) < c by exact_mod_cast hc)
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hXd : X.det = 1 := by
    have hd : P.det = (P.det.re : ℂ) := by
      rw [hP.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    apply mul_right_cancel₀ hunit.ne_zero
    unfold X
    rw [← det_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit, det_smul,
      Fintype.card_fin, det_one, mul_one, ← Complex.ofReal_pow, he, one_mul]
    exact hd.symm
  have hscale (Y : Herm n) : (X*Y).trace.re = c * (P⁻¹*Y).trace.re := by
    unfold X
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hpos {Y : Herm n} (hY : Y.PosSemidef) : 0 ≤ (P⁻¹*Y).trace.re := by
    have hd : (0:ℝ)^n ≤ Y.det.re := by
      rw [zero_pow hn.ne']
      exact (Complex.nonneg_iff.mp hY.det_nonneg).1
    have h := det_to_mixed hn hY le_rfl hd hX hXd
    rw [mul_zero, hscale] at h
    exact nonneg_of_mul_nonneg_right h hc
  constructor
  · have hb := hmix X hX hXd
    rw [hscale] at hb
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hD) hm ha
    refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)) (n:ℝ)).trans ?_
    apply le_of_mul_le_mul_left _ ha'
    calc
      _ = (n:ℝ) * (a-D*t^2) := by field_simp
      _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right hl (hpos hT.posSemidef))
  · have h := hpos hdom
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add, trace_smul, trace_smul,
      trace_one, Fintype.card_fin, Complex.sub_re, Complex.add_re, Complex.smul_re,
      Complex.smul_re, Complex.natCast_re, smul_eq_mul, smul_eq_mul, sub_nonneg] at h
    rwa [mul_comm (n:ℝ)]

end PDEWeak.RoughContact
