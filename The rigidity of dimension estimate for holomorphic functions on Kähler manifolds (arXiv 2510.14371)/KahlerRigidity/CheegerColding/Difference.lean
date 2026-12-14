import KahlerRigidity.RealLaplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# First differences on the real locus

Complex polynomials are evaluated only on real vectors. The first
difference admits an exact continuous extension through scale zero.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MvPolynomial

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Evaluation in real Euclidean coordinates with complex coefficients. -/
def realEval (x : E) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] ℂ :=
  aeval (fun j => (x j : ℂ))

theorem continuous_realEval (P : MvPolynomial (Fin k) ℂ) :
    Continuous (fun x : E => realEval x P) :=
  P.continuous_eval.comp (continuous_pi fun j =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)

theorem eq_zero_of_realEval {P : MvPolynomial (Fin k) ℂ} (h : ∀ x : E, realEval x P = 0) :
    P = 0 := by
  apply eq_of_eval_real
  intro z hz
  let x : E := WithLp.toLp 2 (fun i => (z i).re)
  have hx : (fun j => (x j : ℂ)) = z := by
    funext j
    apply Complex.ext
    · rfl
    · exact (hz j).symm
  rw [map_zero, ← hx]
  exact h x

/-- Difference quotient, including its value at zero. -/
theorem polynomial_difference (P : MvPolynomial (Fin k) ℂ) (x : E) :
    ∃ H : ℝ → E → ℂ, Continuous (Function.uncurry H) ∧
      (∀ r : ℝ, ∀ t : E, realEval x P - realEval (x - r • t) P = (r : ℂ) * H r t) ∧
      (∀ t, H 0 t = ∑ j, (t j : ℂ) * realEval x (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨fun _ _ => 0,continuous_const,by simp [realEval], by simp⟩
  | add p q hp hq =>
    obtain ⟨H,hH,he,hz⟩ := hp
    obtain ⟨G,hG,ge,gz⟩ := hq
    refine ⟨fun r t => H r t + G r t,hH.add hG,?_,?_⟩
    · intro r t
      rw [map_add,map_add,mul_add,← he,← ge]
      ring
    · intro t
      simp only [hz,gz,map_add,mul_add,Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨H,hH,he,hz⟩ := hp
    refine ⟨fun r t => H r t * (x i : ℂ) + realEval (x - r • t) p * (t i : ℂ),?_,?_,?_⟩
    · have hu : Continuous (fun z : ℝ × E => realEval (x - z.1 • z.2) p) :=
        (continuous_realEval p).comp (continuous_const.sub (continuous_fst.smul continuous_snd))
      exact (hH.mul continuous_const).add (hu.mul
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)))
    · intro r t
      have h₁ : realEval (x - r • t) (X i) = (x i : ℂ) - (r : ℂ) * (t i : ℂ) := by
        simp [realEval]
      have h₂ : realEval x (X i) = (x i : ℂ) := aeval_X _ _
      rw [map_mul,map_mul,h₁,h₂,show realEval x p = (r : ℂ) * H r t +
        realEval (x - r • t) p from sub_eq_iff_eq_add.mp (he r t)]
      ring
    · intro t
      simp only [hz,zero_smul,sub_zero,pderiv_mul,map_add,map_mul,mul_add,
        Finset.sum_add_distrib,Finset.sum_mul]
      have h₂ : realEval x (X i) = (x i : ℂ) := aeval_X _ _
      rw [Finset.sum_eq_single i (f := fun j => (t j : ℂ) *
        (realEval x p * realEval x (pderiv j (X i))))]
      · simp only [h₂,pderiv_X_self,map_one,mul_one]
        simp_rw [mul_assoc]
        ring
      · intro j _ hj
        simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp

end KahlerRigidity.CheegerColding
