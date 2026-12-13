import KEBall.LogDetConcavity
import PDEWeak.TestAlgebra

/-!
# Matrix estimate at a maximum of a gradient test

Use the tangent inequality for log det at X to control the trace of
X⁻¹(1+B). The arithmetic-geometric mean inequality then controls det(1+B),
which dominates the trace of B for every positive semidefinite B.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PDEWeak

variable {n : ℕ} {X Y B : Matrix (Fin n) (Fin n) ℂ}

private theorem trace_product_nonneg (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨C, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  change X = Cᴴ * C at hc
  rw [hc, ← Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp (hy.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem sum_le_prod_shift {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (s : Finset (Fin n)) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg (fun j _ => hf j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf i)))
    linarith only [mul_nonneg (hf i) hs]

/-- A positive semidefinite increment contributes at least its trace to
the determinant of the identity plus the increment. -/
theorem do_trace_le_det (hb : B.PosSemidef) : 1 + B.trace.re ≤ (1+B).det.re := by
  let U := hb.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hb.isHermitian.eigenvalues i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hF : F D = B := hb.isHermitian.spectral_theorem.symm
  have hc (A : Matrix (Fin n) (Fin n) ℂ) : (F A).det = A.det := by
    rw [show F A = (U : Matrix (Fin n) (Fin n) ℂ) * A * (star U : Matrix (Fin n) (Fin n) ℂ)
      from Unitary.conjStarAlgAut_apply U A, Matrix.det_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hs : F (1 + D) = 1 + B := by rw [map_add, map_one, hF]
  have hd : 1 + D = Matrix.diagonal (fun i => ((1 + hb.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have ht : B.trace.re = ∑ i, hb.isHermitian.eigenvalues i := by
    rw [hb.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [ht, ← hs, hc, hd, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact sum_le_prod_shift hb.eigenvalues_nonneg Finset.univ

/-- Upper bound for the linearized term from the matrix and log
determinant inequalities at a common point of contact. -/
theorem do_trace_bound (hx : X.PosDef) (hy : Y.PosDef) {D P R : ℝ} (hd : 0 < D)
    (hle : (X + D • (P • X - (1 + B)) - Y).PosSemidef)
    (hlog : -(D*R) ≤ Real.log Y.det.re - Real.log X.det.re) :
    (X⁻¹ * (1+B)).trace.re ≤ P * (n : ℝ) + R := by
  have h₁ := hlog.trans (KEBall.posDef_logdet_tangent hx hy)
  have h₂ := trace_product_nonneg hx.inv.posSemidef hle
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit
  rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hunit, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Complex.sub_re, Complex.natCast_re] at h₁
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hunit, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
    Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.smul_re, Complex.natCast_re,
    smul_eq_mul, smul_eq_mul] at h₂
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁,h₂]

/-- Normalizing the inverse to determinant one allows the mixed trace
estimate to be applied without any a priori bound on the inverse. -/
private theorem det_le_of_trace (hn : 0 < n) (hx : X.PosDef) (hy : Y.PosDef)
    {L : ℝ} (ht : (X⁻¹ * Y).trace.re ≤ L) :
    Y.det.re ≤ X.det.re * L^n := by
  let c := X.det.re ^ (n : ℝ)⁻¹
  let d := Y.det.re ^ (n : ℝ)⁻¹
  have hX := KEBall.posDef_det_re_pos hx
  have hY := KEBall.posDef_det_re_pos hy
  have hc : 0 < c := Real.rpow_pos_of_pos hX _
  have hd : 0 < d := Real.rpow_pos_of_pos hY _
  have hc' : c^n = X.det.re := Real.rpow_inv_natCast_pow hX.le hn.ne'
  have hd' : d^n = Y.det.re := Real.rpow_inv_natCast_pow hY.le hn.ne'
  let A := (c : ℂ) • X⁻¹
  have hA : A.PosDef := hx.inv.smul (show (0 : ℂ) < c by exact_mod_cast hc)
  have hdet : A.det = 1 := by
    have hx' := (Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit
    apply mul_right_cancel₀ hx'.ne_zero
    rw [← Matrix.det_mul, show A * X = (c : ℂ) • 1 by
      unfold A; rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hx'],
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      hc', one_mul]
    exact (KEBall.posDef_det_eq_ofReal_re hx).symm
  have h := InteriorCMA.det_to_mixed hn hy.posSemidef hd.le hd'.le hA hdet
  unfold A at h
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  have hle : d ≤ c * L :=
    (le_mul_of_one_le_left hd.le (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans
      (h.trans (mul_le_mul_of_nonneg_left ht hc.le))
  simpa only [mul_pow, hc', hd'] using pow_le_pow_left₀ hd.le hle n

/-- The algebraic estimate for a positive semidefinite gradient term.
No rank condition on B is required. -/
theorem do_matrix_bound (hn : 0 < n) (hx : X.PosDef) (hy : Y.PosDef) (hb : B.PosSemidef)
    {D P R : ℝ} (hd : 0 < D) (hle : (X + D • (P • X - (1 + B)) - Y).PosSemidef)
    (hlog : -(D*R) ≤ Real.log Y.det.re - Real.log X.det.re) :
    B.trace.re ≤ X.det.re * (P*(n:ℝ) + R)^n := by
  have h := det_le_of_trace hn hx (Matrix.PosDef.one.add_posSemidef hb)
    (do_trace_bound hx hy hd hle hlog)
  exact (le_add_of_nonneg_left zero_le_one).trans ((do_trace_le_det hb).trans h)

end PDEWeak
