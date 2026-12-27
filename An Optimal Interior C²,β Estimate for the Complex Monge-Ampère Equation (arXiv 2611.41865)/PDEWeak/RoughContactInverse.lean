import PDEWeak.RoughCofactor
import InteriorCMA.Determinant

/-!
# From the mixed trace to the trace at a contact point

Subtracting the two mixed inequalities controls the trace of the inverse.
Its determinant floor then bounds it below by a multiple of the identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Matrix InteriorCMA
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PDEWeak.RoughContact

variable {n : ℕ} {P T : Herm n} {m D t A M b G : ℝ}

private theorem trace_comparison {κ : ℝ} (hT : T.PosDef)
    (h : (P - κ • (1 : Herm n)).PosSemidef) :
    κ * T.trace.re ≤ (P * T).trace.re := by
  have htr : 0 ≤ (T * (P - κ • (1 : Herm n))).trace.re := by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.posSemidef.nonneg
    change T = Cᴴ * C at hC
    rw [hC, ← Matrix.trace_mul_cycle]
    exact (RCLike.nonneg_iff.mp (h.mul_mul_conjTranspose_same C).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, sub_nonneg,
    Matrix.trace_mul_comm] at htr
  exact htr

/-- The contact trace bound in Section 4, with explicit dependence on the barrier. -/
theorem trace_upper (hn : 0 < n) (hP : P.PosDef) (hT : T.PosDef) (hm : 0 < m)
    (hD : 0 ≤ D) (hG : 0 < G) (hdet : P.det.re ≤ G^n) (hb : 0 < b)
    (hb1 : b ≤ 1) (hM : t^2 < M) (hA : A = 4*M/b) (hA1 : A ≤ 1)
    (hlo : (n:ℝ) - (n:ℝ)*D/m*t^2 ≤ (P⁻¹*T).trace.re)
    (hhi : (P⁻¹*T).trace.re + 2*M*(P⁻¹).trace.re ≤ (n:ℝ)*(1+A)) :
    T.trace.re ≤ 2*(n:ℝ)*G^n*(2*(n:ℝ)+(n:ℝ)*D/m)^(n-1) / b^(n-1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hM' : 0 < M := (sq_nonneg _).trans_lt hM
  have hI : 0 ≤ (P⁻¹).trace.re := (RCLike.nonneg_iff.mp hP.inv.posSemidef.trace_nonneg).1
  have hmix : (P⁻¹*T).trace.re ≤ 2*(n:ℝ) := by
    linarith only [hhi, mul_le_mul_of_nonneg_left hA1 hn'.le,
      mul_nonneg (show 0 ≤ 2*M by positivity) hI]
  let E := (n:ℝ)*D/m
  have hE : 0 ≤ E := by unfold E; positivity
  let R := (2*(n:ℝ)+E)/b
  have hR : 0 < R := by unfold R; positivity
  have ht : (P⁻¹).trace.re ≤ R := by
    have he : E*t^2 ≤ E*(2*M/b) := by
      refine mul_le_mul_of_nonneg_left (hM.le.trans ?_) hE
      rw [le_div_iff₀ hb]
      linarith only [mul_le_mul_of_nonneg_left hb1 hM'.le, hM']
    change (n:ℝ) - E*t^2 ≤ (P⁻¹*T).trace.re at hlo
    apply le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
    calc
      _ ≤ (n:ℝ)*A + E*(2*M/b) := by linarith only [hhi, hlo, he]
      _ = 2*M*R := by rw [hA]; unfold R; ring
  have hinv : (G^n)⁻¹ ≤ (P⁻¹).det.re := by
    have hp : P.det = (P.det.re : ℂ) := by
      rw [hP.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
      rfl
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hp, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact (inv_le_inv₀ (pow_pos hG n) ((RCLike.pos_iff.mp hP.det_pos).1)).mpr hdet
  have h := (trace_comparison hT (trace_floor hP.inv.posSemidef hinv hR ht)).trans hmix
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hR _),
    inv_mul_le_iff₀ (pow_pos hG n)] at h
  refine h.trans_eq ?_
  unfold R E
  rw [div_pow]
  ring

end PDEWeak.RoughContact
