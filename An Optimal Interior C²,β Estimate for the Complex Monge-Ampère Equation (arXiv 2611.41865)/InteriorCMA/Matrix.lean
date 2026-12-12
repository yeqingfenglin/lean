import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Determinants at a contact point

We conjugate the increment by the inverse square root of the positive
matrix. Each generalized eigenvalue is bounded above by testing a single
factor in a determinant product. The determinant lower bounds and this
upper bound control the smallest generalized eigenvalue.

The congruence and spectral calculations adapt the KE-ball modules
DirichletDeterminantComparison and BedfordTaylorQuadraticDeterminant
(Apache License 2.0). The trace comparison uses only mathlib.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped ComplexOrder MatrixOrder Matrix
open Matrix
namespace InteriorCMA

variable {n : ℕ} {T H : Matrix (Fin n) (Fin n) ℂ}

private theorem det_real (hT : T.PosDef) : T.det = (T.det.re : ℂ) := by
  rw [hT.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  rfl

private theorem congruence (hT : T.PosDef) (hH : H.PosSemidef) :
    ∃ S B : Matrix (Fin n) (Fin n) ℂ, S.PosDef ∧ B.PosSemidef ∧
      S * S = T ∧ S * B * S = H := by
  let S := CFC.sqrt T
  have hp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have hsq : S * S = T := by
    rw [← sq]
    exact CFC.sq_sqrt T hT.posSemidef.nonneg
  have hdet : IsUnit S.det := by
    have h := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit
    rw [← hsq, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hS := hp.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  refine ⟨S, S⁻¹ * H * S⁻¹, hS, ?_, hsq, ?_⟩
  · simpa only [hS.inv.isHermitian.eq] using hH.mul_mul_conjTranspose_same S⁻¹
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private theorem sandwich_det {S B : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef)
    (hsq : S * S = T) :
    (S * B * S).det.re = T.det.re * B.det.re := by
  rw [← hsq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_real hS]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem det_increment {S B : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef)
    (hB : B.PosSemidef) (hsq : S * S = T) (hSB : S * B * S = H) (t : ℝ) :
    (T + t • H).det.re = T.det.re * ∏ i, (1 + t * hB.isHermitian.eigenvalues i) := by
  have he : S * (1 + t • B) * S = T + t • H := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hsq, hSB]
  rw [← he, sandwich_det hS hsq]
  let U := hB.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hF : F D = B := hB.isHermitian.spectral_theorem.symm
  have hc (M : Matrix (Fin n) (Fin n) ℂ) : (F M).det = M.det := by
    rw [show F M = (U : Matrix (Fin n) (Fin n) ℂ) * M * (star U : Matrix (Fin n) (Fin n) ℂ) from
      Unitary.conjStarAlgAut_apply U M, Matrix.det_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hs : F (1 + (t:ℂ) • D) = 1 + t • B := by
    rw [map_add, map_one, map_smul, hF]
    congr 1
  have hd : 1 + (t:ℂ) • D =
      Matrix.diagonal (fun i => ((1 + t * hB.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [← hs, hc, hd, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem det_re_add_ge (hT : T.PosDef) (hH : H.PosSemidef) :
    T.det.re ≤ (T + H).det.re := by
  obtain ⟨S,B,hS,hB,hsq,hSB⟩ := congruence hT hH
  have hd := det_increment hS hB hsq hSB 1
  rw [one_smul] at hd
  rw [hd]
  have h : 0 < T.det.re := (RCLike.pos_iff.mp hT.det_pos).1
  apply le_mul_of_one_le_right h.le
  exact Finset.one_le_prod fun i _ => le_add_of_nonneg_right
    (mul_nonneg zero_le_one (hB.eigenvalues_nonneg i))

private theorem lower_eigenvalues (hn : 2 ≤ n) {m d R : ℝ} (hm : 0 < m) (hd : m ≤ d)
    (hR : 0 < R) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hprod : m ≤ d * ∏ i, b i) (hub : ∀ i, d * b i ≤ R) (i : Fin n) :
    m / (R * (R/m)^(n-2)) ≤ b i := by
  have hd' := hm.trans_le hd
  have htail : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, b j) ≤ (R/d)^(n-1) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)).erase i) (f := b)
      (g := fun _ => R/d) (fun j _ => hb j)
      (fun j _ => (le_div_iff₀ hd').mpr (by rw [mul_comm]; exact hub j))
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] using h
  have hmul : d * (R/d)^(n-1) ≤ R * (R/m)^(n-2) := by
    rw [show n-1 = (n-2)+1 by omega, pow_succ', ← mul_assoc, mul_div_cancel₀ _ hd'.ne']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR.le hm hd) _) hR.le
  rw [div_le_iff₀ (by positivity)]
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), mul_left_comm] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left htail hd'.le).trans hmul) (hb i))

theorem lower_matrix {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosSemidef)
    {a : ℝ} (h : ∀ i, a ≤ hB.isHermitian.eigenvalues i) :
    (B - a • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  let U := hB.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hF : F D = B := hB.isHermitian.spectral_theorem.symm
  have hd : D - (a:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => ((hB.isHermitian.eigenvalues i - a : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hpos : (D - (a:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    rw [hd, Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i), rfl⟩
  have he : F (D - (a:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = B - a • 1 := by
    rw [map_sub, map_smul, map_one, hF]
    congr 1
  rw [← he]
  exact hpos.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℂ)

/-- Quantitative trace estimate at the determinant contact in Proposition 3.1.
Only positivity is used for the size of the increment. -/
theorem trace_comparison (hn : 2 ≤ n) {m D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : Matrix (Fin n) (Fin n) ℂ, T.PosDef → H.PosDef →
      m ≤ T.det.re → m ≤ H.det.re → ∀ A : ℝ, 0 < A → A ≤ 1 →
      (T + (A/2) • H).det.re ≤ T.det.re + D*A → T.trace.re ≤ C * H.trace.re := by
  let R := 2*D + 1
  have hR : 0 < R := by unfold R; positivity
  let a := m / (R * (R/m)^(n-2))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹, by positivity, ?_⟩
  intro T H hT hH ht hh A hA _ hinc
  obtain ⟨S,B,hS,hB,hsq,hSB⟩ := congruence hT hH.posSemidef
  let b := hB.isHermitian.eigenvalues
  have hb (i) : 0 ≤ b i := hB.eigenvalues_nonneg i
  have hprod : m ≤ T.det.re * ∏ i, b i := by
    have he : H.det.re = T.det.re * B.det.re := hSB ▸ sandwich_det (B := B) hS hsq
    rw [he, hB.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod] at hh
    exact hh
  rw [det_increment hS hB hsq hSB] at hinc
  have hub (i) : T.det.re * b i ≤ R := by
    let f (j : Fin n) := 1 + A/2 * b j
    have hf (j) : 1 ≤ f j := le_add_of_nonneg_right
      (mul_nonneg (by positivity) (hb j))
    have hi : f i ≤ ∏ j, f j := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hf i))
        (Finset.one_le_prod (fun j _ => hf j))
    have he := (mul_le_mul_of_nonneg_left hi (hm.trans_le ht).le).trans hinc
    change T.det.re * (1 + A / 2 * b i) ≤ T.det.re + D * A at he
    apply le_of_mul_le_mul_left _ hA
    unfold R
    linarith only [he,hA]
  have hlo : (B - a • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef :=
    lower_matrix hB (lower_eigenvalues hn hm ht hR hb hprod hub)
  have hx := hlo.mul_mul_conjTranspose_same S
  rw [hS.isHermitian.eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_mul, Matrix.smul_mul, hSB, hsq] at hx
  have hr : 0 ≤ (H - a • T).trace.re := (RCLike.nonneg_iff.mp hx.trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at hr
  exact (le_inv_mul_iff₀ ha).mpr (sub_nonneg.mp hr)

end InteriorCMA
