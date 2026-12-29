import CheegerColding.GramInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth polynomial weights for transferring a derivative through a Gram matrix

Cramer's rule supplies a coefficient on the whole matrix space, including
the singular matrices. No inverse or lower bound on singular values is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped ContDiff Matrix

variable {j : ℕ}

abbrev GramArray (j : ℕ) := Fin j → Fin j → ℝ

private theorem smooth_product {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1:ℝ)) : ContDiff ℝ ∞ (fun _ : E => (1:ℝ)))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private theorem smooth_determinant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin j) (Fin j) ℝ)
    (hA : ∀ i l, ContDiff ℝ ∞ (fun x => A x i l)) :
    ContDiff ℝ ∞ (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul
    (smooth_product _ (f := fun i x => A x (σ i) i) (fun i => hA (σ i) i))

def gramWeight (G : GramArray j) : ℝ := (Matrix.of G).det^2

def gramCoefficient (i : Fin j) (p : GramArray j × (Fin j → ℝ)) :=
  (Matrix.of p.1).det * (Matrix.of p.1).cramer p.2 i

theorem gramWeight_nonneg (G : GramArray j) : 0 ≤ gramWeight G := sq_nonneg _

theorem gramWeight_smooth (j : ℕ) : ContDiff ℝ ∞ (gramWeight (j := j)) := by
  have h := smooth_determinant (j := j) (E := GramArray j) Matrix.of (fun i l =>
    (contDiff_apply ℝ ℝ l).comp (contDiff_apply ℝ (Fin j → ℝ) i))
  exact h.pow 2

theorem gramCoefficient_smooth (i : Fin j) : ContDiff ℝ ∞ (gramCoefficient i) := by
  let E := GramArray j × (Fin j → ℝ)
  have h (l k : Fin j) : ContDiff ℝ ∞ (fun p : E => p.1 l k) :=
    (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin j → ℝ) l).comp contDiff_fst)
  unfold gramCoefficient
  simp_rw [Matrix.cramer_apply]
  apply (smooth_determinant (fun p : E => Matrix.of p.1) h).mul
  apply smooth_determinant
  intro l k
  simp only [Matrix.updateCol_apply,Matrix.of_apply]
  by_cases hk : k = i
  · simp only [if_pos hk]
    exact (contDiff_apply ℝ ℝ l).comp contDiff_snd
  simpa only [if_neg hk] using h l k

theorem weighted_cramer (G : GramArray j) (v : Fin j → ℝ) :
    (∑ i, gramCoefficient i (G,v) • (fun l => G l i)) = gramWeight G • v := by
  have h := (Matrix.of G).mulVec_cramer v
  ext k
  have h' := congrFun h k
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul] at h'
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gramCoefficient,gramWeight]
  calc
    _ = (Matrix.of G).det * ∑ i, G k i * (Matrix.of G).cramer v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h']; ring

end CheegerColding
