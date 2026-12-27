import PDEWeak.LLZContract

/-!
# The induced inner product on the connection tensor

The first argument of each pairing is complex linear. The metric
is allowed to depend on the point when it is differentiated later.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

/-- Pair two endomorphisms, using the metric on the upper index and
the inverse metric on the lower index. -/
def gram (G B C : Mat n) : ℂ := (G⁻¹ * B * G * Cᴴ).trace

def pair (G : Mat n) (T V : Tensor n) : ℂ :=
  contract G⁻¹ (fun k l => gram G (T k) (V l))

def sectionPair (u : E n → ℝ) (T V : Section3 n) (x : E n) : ℂ :=
  pair (complexHessian u x) (fun k => T k x) (fun k => V k x)

variable {G : Mat n}

theorem gram_star (hg : G.PosDef) (B C : Mat n) :
    star (gram G B C) = gram G C B := by
  unfold gram
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hg.inv.isHermitian.eq,hg.isHermitian.eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem gram_add (G B C D : Mat n) :
    gram G (B+C) D = gram G B D + gram G C D := by
  simp only [gram,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]

theorem gram_sub (G B C D : Mat n) :
    gram G (B-C) D = gram G B D - gram G C D := by
  simp only [gram,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]

theorem gram_smul (G B C : Mat n) (a : ℂ) :
    gram G (a • B) C = a * gram G B C := by
  simp only [gram,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem gram_smul_right (G B C : Mat n) (a : ℂ) :
    gram G B (a • C) = star a * gram G B C := by
  simp only [gram,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem gram_sum {ι : Type} [Fintype ι] (G : Mat n) (F : ι → Mat n) (B : Mat n) :
    gram G (∑ k, F k) B = ∑ k, gram G (F k) B := by
  simp only [gram, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]

theorem pair_star (hg : G.PosDef) (T V : Tensor n) :
    star (pair G T V) = pair G V T := by
  have he (i j : Fin n) : star (G⁻¹ j i) = G⁻¹ i j :=
    congrArg (fun M : Mat n => M i j) hg.inv.isHermitian.eq
  simp only [pair, contract,smul_eq_mul, star_sum,star_mul,gram_star hg,he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_zero (G : Mat n) (V : Tensor n) : pair G 0 V = 0 := by
  simp [pair,contract,gram]

theorem pair_add (G : Mat n) (T V W : Tensor n) :
    pair G (T+V) W = pair G T W + pair G V W := by
  simp only [pair,Pi.add_apply,gram_add,contract_add]

theorem pair_sub (G : Mat n) (T V W : Tensor n) :
    pair G (T-V) W = pair G T W - pair G V W := by
  simp only [pair,Pi.sub_apply,gram_sub,contract_sub]

theorem pair_smul (G : Mat n) (T V : Tensor n) (a : ℂ) :
    pair G (a • T) V = a * pair G T V := by
  unfold pair contract
  simp only [Pi.smul_apply,gram_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_smul_right (G : Mat n) (T V : Tensor n) (a : ℂ) :
    pair G T (a • V) = star a * pair G T V := by
  unfold pair contract
  simp only [Pi.smul_apply,gram_smul_right,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_add_right (hg : G.PosDef) (T V W : Tensor n) :
    pair G T (V+W) = pair G T V + pair G T W := by
  rw [← pair_star hg,pair_add,star_add,pair_star hg,pair_star hg]

theorem pair_sum {ι : Type} [Fintype ι] (G : Mat n) (F : ι → Tensor n) (T : Tensor n) :
    pair G (∑ i, F i) T = ∑ i, pair G (F i) T := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [pair_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,pair_add,ih]

end PDEWeak.Calabi
