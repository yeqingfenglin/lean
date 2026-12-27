import PDEWeak.LLZBochner
import PDEWeak.LLZPositive

/-!
# Absorption of the two cross terms

Complete a square for each of the holomorphic and antiholomorphic
derivatives. No differentiability of the square root of the norm is
needed at its zeros.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open KEBall KEBallProbe Matrix Filter Set
open scoped ComplexOrder ContDiff BigOperators Matrix Matrix.Norms.Elementwise Topology
noncomputable section

namespace PDEWeak.Calabi
variable {n : ℕ}

variable {G A : Mat n}

theorem contraction_linear (A : Mat n) (F : Fin n → Fin n → ℂ) (a : ℂ) :
    contract A (fun i j => a * F i j) = a * contract A F := by
  simp only [contract,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contraction_right (A : Mat n) (F : Fin n → Fin n → ℂ) (a : ℂ) :
    contract A (fun i j => F i j * a) = contract A F * a := by
  simp only [contract,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem rank_one_positive (d : Fin n → ℂ) : Positive (fun i j => d i * star (d j)) := by
  intro z
  have he : (∑ i, ∑ j, z i * (star (z j) * (d i * star (d j)))) =
      (∑ i, z i * d i) * star (∑ i, z i * d i) := by
    simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [he,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem expanded_squares (hg : G.PosDef) (p : ℝ) (d : Fin n → ℂ)
    (T : Tensor n) (D B : Fin n → Tensor n) (i j : Fin n) :
    pair G ((p:ℂ) • D i + (2*d i) • T) ((p:ℂ) • D j + (2*d j) • T) +
    pair G ((p:ℂ) • B j + (2*star (d j)) • T) ((p:ℂ) • B i + (2*star (d i)) • T) =
    (p:ℂ)^2 * (pair G (B j) (B i) + pair G (D i) (D j)) +
    (2*(p:ℂ)) * (d i * (pair G (B j) T + pair G T (D j)) +
      star (d j) * (pair G (D i) T + pair G T (B i))) +
    8 * ((d i * star (d j)) * pair G T T) := by
  have he : star (p:ℂ) = p := by simp
  simp only [pair_add,pair_add_right hg,pair_smul,pair_smul_right,star_mul,
    star_ofNat, star_star,he]
  ring

theorem squares (hg : G.PosDef) (ha : A.PosSemidef) (p : ℝ) (d : Fin n → ℂ)
    (T : Tensor n) (D B : Fin n → Tensor n) :
    0 ≤ (contract A (fun i j =>
      (p:ℂ)^2 * (pair G (B j) (B i) + pair G (D i) (D j)) +
      (2*(p:ℂ)) * (d i * (pair G (B j) T + pair G T (D j)) +
        star (d j) * (pair G (D i) T + pair G T (B i))) +
      8 * ((d i * star (d j)) * pair G T T))).re := by
  simp_rw [← expanded_squares hg p d T D B]
  rw [contract_add,Complex.add_re]
  exact add_nonneg
    (contract_nonneg ha (pair_positive hg (fun i => (p:ℂ) • D i + (2*d i) • T)))
    (contract_nonneg ha (pair_positive_rev hg (fun j => (p:ℂ) • B j + (2*star (d j)) • T)))

variable {u : E n → ℝ} {x : E n} {c : ℝ} {U : Set (E n)}

/-- The derivative part of the product rule. -/
def cross (u : E n → ℝ) (x : E n) (d : Fin n → ℂ) (i j : Fin n) : ℂ :=
  d i * partialBar j (fun y => (S u y : ℂ)) x +
    star (d j) * partialZ i (fun y => (S u y : ℂ)) x

theorem absorption (h : ContDiff ℝ ∞ u) (hU : IsOpen U)
    (hp : ∀ y ∈ U, (complexHessian u y).PosDef)
    (hd : ∀ y ∈ U, (complexHessian u y).det.re = c) (hx : x ∈ U)
    (p : ℝ) (d : Fin n → ℂ) :
    let A := (complexHessian u x)⁻¹
    0 ≤ ((p:ℂ)^2 * contract A (fun i j => complexHessian (S u) x i j) +
      (2*(p:ℂ)) * contract A (cross u x d) +
      8 * (contract A (fun i j => d i * star (d j)) * (S u x : ℂ))).re := by
  dsimp only
  rw [bochner h hU hp hd hx,S_complex (hp x hx)]
  unfold cross
  simp only [S_Z h hU hp hx,S_Zb h hU hp hx]
  rw [← contract_add,← contraction_linear,← contraction_linear _ _ (2*(p:ℂ)),
    ← contraction_right,← contraction_linear _ _ 8,← contract_add,← contract_add]
  exact squares (hp x hx) (hp x hx).inv.posSemidef p d (slice (Γ u) x)
    (fun i => slice (nabla u i (Γ u)) x) (fun j => slice (anti j (Γ u)) x)

end PDEWeak.Calabi
