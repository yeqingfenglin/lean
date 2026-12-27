import PDEWeak.RoughContactLocal

/-!
# The trace minimum and the matrix bounds for Green averages

The determinant-one trace test attains its minimum at a scalar multiple
of the inverse. The Green mean of the density root lies below this
minimum. The resulting determinant estimates and both matrix bounds
hold on the closed unit ball, with the quadratic deficit kept explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Set Matrix InteriorCMA
open scoped ComplexOrder MatrixOrder
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {H : Herm n} {o z : ComplexModel n} {u g : ComplexModel n → ℝ}
  {α m G D K κ t : ℝ}

/-- Values of the normalized mixed trace over positive definite
Hermitian matrices of determinant one. -/
def traceValues (H : Herm n) : Set ℝ :=
  {a | ∃ M : Herm n, M.PosDef ∧ M.det = 1 ∧ (M * H).trace.re / (n:ℝ) = a}

/-- The determinant root is the attained minimum of the normalized trace. -/
theorem determinantTraceMinimum (hn : 0 < n) (hH : H.PosDef) :
    IsLeast (traceValues H) (H.det.re ^ (n:ℝ)⁻¹) := by
  let a := H.det.re ^ (n:ℝ)⁻¹
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := (Complex.pos_iff.mp hH.det_pos).1
  have ha : 0 < a := Real.rpow_pos_of_pos hd _
  have he : a^n = H.det.re := Real.rpow_inv_natCast_pow hd.le hn.ne'
  constructor
  · let M : Herm n := (a:ℂ) • H⁻¹
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
    have hprod : M * H = (a:ℂ) • (1 : Herm n) := by
      unfold M
      rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]
    refine ⟨M, hH.inv.smul (show (0:ℂ) < a by exact_mod_cast ha), ?_, ?_⟩
    · apply mul_right_cancel₀ hu.ne_zero
      rw [← det_mul, hprod, det_smul, Fintype.card_fin, det_one, mul_one,
        ← Complex.ofReal_pow, he, one_mul, hH.isHermitian.det_eq_prod_eigenvalues,
        ← RCLike.ofReal_prod]
      rfl
    · rw [hprod, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.natCast_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_div_cancel_right₀ _ hn'.ne']
  · rintro _ ⟨M,hM,hdet,rfl⟩
    rw [le_div_iff₀ hn', mul_comm]
    exact det_to_mixed hn hH.posSemidef ha.le he.le hM hdet

/-- The infimum formula of Section 2, with the determinant on the left. -/
theorem determinantTraceInfimum (hn : 0 < n) (hH : H.PosDef) :
    H.det.re ^ (n:ℝ)⁻¹ = sInf (traceValues H) :=
  (determinantTraceMinimum hn hH).csInf_eq.symm

/-- Each eigenvalue of a positive semidefinite matrix is at most its
trace, so the trace bound gives a Loewner upper bound. -/
theorem matrix_le_of_trace (hH : H.PosSemidef) (ht : H.trace.re ≤ K) :
    H ≤ K • (1 : Herm n) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine le_algebraMap_of_spectrum_le ?_ hH.isHermitian
  rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  have he : H.trace.re = ∑ j, hH.isHermitian.eigenvalues j := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  rw [he] at ht
  exact (Finset.single_le_sum (fun j _ => hH.eigenvalues_nonneg j)
    (Finset.mem_univ i)).trans ht

/-- The Green Hessian bounds of Section 2. The coefficient in the
determinant deficit is displayed separately from the gradient constant. -/
theorem Bounds.green_matrix (P : Bounds n α m G D K κ) (s : Prepared o u g α m G D K)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hz : z ∈ closedBall o 1) :
    let H := averageHessian u t z
    H.PosDef ∧
      (κ * t^(((n:ℝ)-1)*(1-α))) • (1 : Herm n) ≤ H ∧
      H ≤ (K * t^(-(1-α))) • (1 : Herm n) ∧
      IsLeast (traceValues H) (H.det.re ^ (n:ℝ)⁻¹) ∧
      H.det.re ^ (n:ℝ)⁻¹ = sInf (traceValues H) ∧
      green g t z ≤ H.det.re ^ (n:ℝ)⁻¹ ∧
      (green g t z)^n ≤ H.det.re ∧
      g z ^ n - (D * (n:ℝ) * G^(n-1)) * t^2 ≤ (green g t z)^n ∧
      m^n ≤ (green g t z)^n ∧ m^n ≤ H.det.re ∧ κ ≤ H.det.re := by
  have hn : 0 < n := by have := P.dim; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,_,hp,hm,hlo,htr,_⟩ := (P.scales s.laws s.grad s.estimate).point t ht ht' z hz
  obtain ⟨hgz,hG⟩ := s.estimate.values z hz
  obtain ⟨hg,hdef⟩ := s.estimate.lower t ht ht' z hz
  rw [Real.rpow_two] at hdef
  have hpos := P.pos.trans_le hg
  have hmin := determinantTraceMinimum hn hp
  have hroot : green g t z ≤ (averageHessian u t z).det.re ^ (n:ℝ)⁻¹ := by
    obtain ⟨M,hM,hd,he⟩ := hmin.1
    rw [← he, le_div_iff₀ hn', mul_comm]
    exact s.laws.mixed t ht ht' z hz M hM hd
  have hκ := P.floor_scale.trans (div_le_self (pow_nonneg P.pos.le n) (one_le_pow₀ P.size))
  refine ⟨hp, ?_, matrix_le_of_trace hp.posSemidef htr, hmin, hmin.csInf_eq.symm,
    hroot, ?_, ?_, pow_le_pow_left₀ P.pos.le hg n, hm, hκ.trans hm⟩
  · refine le_trans ?_ (Matrix.le_iff.mpr hlo)
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right P.floor_scale (by positivity)))
  · exact (pow_le_pow_left₀ hpos.le hroot n).trans_eq
      (Real.rpow_inv_natCast_pow (Complex.pos_iff.mp hp.det_pos).1.le hn.ne')
  · have hd := root_deficit (n := n) hgz hpos.le hG (mul_nonneg P.source (sq_nonneg t)) hdef
    linarith only [hd]

end PDEWeak.RoughContact
