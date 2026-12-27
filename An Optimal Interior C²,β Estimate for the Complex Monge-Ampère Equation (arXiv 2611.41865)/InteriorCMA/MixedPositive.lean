import InteriorCMA.Analysis

/-!
# Positivity from the mixed trace inequality

Determinant normalization gives the sign of the trace against any
positive definite matrix. Adding εI then passing to the limit extends
it to the rank-one tests that characterize positivity.
-/
set_option autoImplicit false
open Filter Matrix
open scoped Topology ComplexOrder MatrixOrder
namespace InteriorCMA

theorem mixed_positive {n : ℕ} {H : Herm n} {g : ℝ} (hn : 0 < n)
    (hH : H.IsHermitian) (hg : 0 ≤ g)
    (hmix : ∀ M : Herm n, M.PosDef → M.det = 1 →
      (n:ℝ) * g ≤ (M * H).trace.re) :
    H.PosSemidef := by
  have hp (T : Herm n) (hT : T.PosDef) : 0 ≤ (T * H).trace.re := by
    let a := T.det.re ^ (n:ℝ)⁻¹
    have hd : 0 < T.det.re := (RCLike.pos_iff.mp hT.det_pos).1
    have ha : 0 < a := by dsimp [a]; positivity
    have he : a^n = T.det.re := Real.rpow_inv_natCast_pow hd.le hn.ne'
    have hdet : T.det = (T.det.re : ℂ) := by
      rw [hT.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    let M : Herm n := ((a⁻¹:ℝ):ℂ) • T
    have hi := inv_pos.mpr ha
    have hM : M.PosDef := hT.smul (show (0:ℂ) < ((a⁻¹:ℝ):ℂ) by exact_mod_cast hi)
    have hMdet : M.det = 1 := by
      unfold M
      rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, inv_pow, he,
        hdet, Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne',
        Complex.ofReal_one]
    have h := (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hg).trans (hmix M hM hMdet)
    unfold M at h
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    exact nonneg_of_mul_nonneg_right h hi
  have hs (T : Herm n) (hT : T.PosSemidef) : 0 ≤ (T * H).trace.re := by
    have ht : Tendsto (fun ε : ℝ => (T * H).trace.re + ε * H.trace.re)
        (𝓝[>] 0) (𝓝 (T * H).trace.re) := by
      have hc : Continuous (fun ε : ℝ => (T * H).trace.re + ε * H.trace.re) := by fun_prop
      simpa only [zero_mul, add_zero] using ((hc.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := hp _ (Matrix.PosDef.posSemidef_add hT (Matrix.PosDef.one.smul
      (show 0 < ε from hε)))
    rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul] at h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro v
  have h := hs _ (Matrix.posSemidef_vecMulVec_self_star v)
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm] at h
  exact Complex.nonneg_iff.mpr ⟨h, (hH.im_star_dotProduct_mulVec_self v).symm⟩

end InteriorCMA
