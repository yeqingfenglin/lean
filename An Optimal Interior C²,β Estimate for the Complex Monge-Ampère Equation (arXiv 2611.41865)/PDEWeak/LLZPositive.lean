import PDEWeak.LLZPair

/-!
# Positivity of contractions

We factor the positive matrix once and collect each row into a
single vector. This works for either of the two tensor pairings.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

open scoped MatrixOrder
variable {G A : Mat n}

theorem trace_nonneg (ha : A.PosSemidef) (hg : G.PosSemidef) :
    0 ≤ (A*G).trace.re := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  change A = Rᴴ*R at hR
  rw [hR,← Matrix.trace_mul_cycle]
  exact (RCLike.nonneg_iff.mp (hg.mul_mul_conjTranspose_same R).trace_nonneg).1

theorem gram_nonneg (hg : G.PosDef) (B : Mat n) : 0 ≤ (gram G B B).re := by
  simpa only [gram,mul_assoc] using
    trace_nonneg hg.inv.posSemidef (hg.posSemidef.mul_mul_conjTranspose_same B)

theorem gram_sum_right (hg : G.PosDef) {ι : Type} [Fintype ι] (B : Mat n) (F : ι → Mat n) :
    gram G B (∑ i, F i) = ∑ i, gram G B (F i) := by
  rw [← gram_star hg,gram_sum,star_sum]
  simp_rw [gram_star hg]

theorem pair_sum_right (hg : G.PosDef) {ι : Type} [Fintype ι] (T : Tensor n) (F : ι → Tensor n) :
    pair G T (∑ i, F i) = ∑ i, pair G T (F i) := by
  rw [← pair_star hg,pair_sum,star_sum]
  simp_rw [pair_star hg]

def Positive (F : Fin n → Fin n → ℂ) : Prop :=
  ∀ z : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, z i * (star (z j) * F i j)).re

theorem contract_nonneg (ha : A.PosSemidef) {F : Fin n → Fin n → ℂ} (h : Positive F) :
    0 ≤ (contract A F).re := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  change A = Rᴴ*R at hR
  have he : contract A F = ∑ l, ∑ i, ∑ j, R l i * (star (R l j) * F i j) := by
    rw [hR,Finset.sum_comm (f := fun l i => ∑ j, R l i * (star (R l j) * F i j))]
    simp only [contract,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he,Complex.re_sum]
  exact Finset.sum_nonneg fun l _ => h (R l)

theorem gram_positive (hg : G.PosDef) (T : Tensor n) :
    Positive (fun i j => gram G (T i) (T j)) := by
  intro z
  have h := gram_nonneg hg (∑ i, z i • T i)
  simp only [gram_sum,gram_sum_right hg,gram_smul,gram_smul_right,Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simpa only [mul_left_comm] using h

theorem pair_nonneg (hg : G.PosDef) (T : Tensor n) : 0 ≤ (pair G T T).re :=
  contract_nonneg hg.inv.posSemidef (gram_positive hg T)

theorem pair_positive (hg : G.PosDef) (T : Fin n → Tensor n) :
    Positive (fun i j => pair G (T i) (T j)) := by
  intro z
  have h := pair_nonneg hg (∑ i, z i • T i)
  simp only [pair_sum,pair_sum_right hg,pair_smul,pair_smul_right,Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simpa only [mul_left_comm] using h

theorem pair_positive_rev (hg : G.PosDef) (T : Fin n → Tensor n) :
    Positive (fun i j => pair G (T j) (T i)) := by
  intro z
  have h := pair_positive hg T (fun i => star (z i))
  rw [Finset.sum_comm] at h
  simp only [star_star] at h
  simpa only [mul_left_comm] using h

theorem trace_dominates (ha : A.PosDef) :
    ((A.trace.re : ℂ) • (1 : Mat n) - A).PosSemidef := by
  let U := ha.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  let d : Fin n → ℂ := fun i => ha.isHermitian.eigenvalues i
  have hA' : A = e (diagonal d) := ha.isHermitian.spectral_theorem
  have he : (A.trace.re : ℂ) • (1 : Mat n) - A =
      e (diagonal fun i => (A.trace.re : ℂ) - d i) := by
    conv_lhs =>
      rhs
      rw [hA']
    have hh : (diagonal fun _ : Fin n => (A.trace.re : ℂ)) =
        (A.trace.re : ℂ) • (1 : Mat n) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [← Matrix.diagonal_sub,hh,map_sub,map_smul,map_one]
  rw [he,Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hTrace : A.trace.re = ∑ i, ha.isHermitian.eigenvalues i := by
    rw [ha.isHermitian.trace_eq_sum_eigenvalues,← RCLike.ofReal_sum]
    rfl
  have hi : ha.isHermitian.eigenvalues i ≤ A.trace.re := by
    rw [hTrace]
    exact Finset.single_le_sum (fun j _ => (ha.eigenvalues_pos j).le) (Finset.mem_univ i)
  exact sub_nonneg.mpr (Complex.real_le_real.mpr hi)

theorem contract_trace (ha : A.PosDef) {F : Fin n → Fin n → ℂ} (h : Positive F) :
    (contract A F).re ≤ A.trace.re * ∑ i, (F i i).re := by
  have he (B : Mat n) :
      contract ((B.trace.re : ℂ) • (1 : Mat n) - B) F =
      (B.trace.re : ℂ) * ∑ i, F i i - contract B F := by
    simp only [contract,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,
      Finset.sum_sub_distrib,Finset.mul_sum]
    simp [Matrix.one_apply]
  have ht := contract_nonneg (trace_dominates ha) h
  rw [he,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero, Complex.re_sum] at ht
  exact sub_nonneg.mp ht

end PDEWeak.Calabi
