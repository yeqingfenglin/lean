import KahlerRigidity.Harmonic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The Euclidean Laplacian on mixed real and complex domains

For a polynomial restricted to the mixed domain, second real derivatives
in the two directions of a complex coordinate cancel. We identify the
remaining operator with the formal Laplacian including the converse,
using uniqueness of polynomials on products of infinite sets.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial

variable {σ : Type*}

/-- A mixed domain with real coordinates indexed by s. -/
def mixedDomain {σ : Type*} (s : Finset σ) : Set (σ → ℂ) :=
  {x | ∀ i ∈ s, (x i).im = 0}

theorem eq_of_eval_real {P Q : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, (∀ i, (z i).im = 0) → eval z P = eval z Q) : P = Q := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  apply h
  intro i
  obtain ⟨r,hr⟩ := hz i (Set.mem_univ i)
  rw [← hr, Complex.ofReal_im]

section Derivatives
variable [DecidableEq σ]

/-- Move by tc in coordinate i, with real parameter t. -/
def axis (z : σ → ℂ) (i : σ) (c : ℂ) (t : ℝ) (j : σ) :=
  z j + (t : ℂ) * (if j = i then c else 0)

theorem axis_deriv (z : σ → ℂ) (i : σ) (c : ℂ) (P : MvPolynomial σ ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => eval (axis z i c r) P)
      (c * eval (axis z i c t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const t a)
  | add p q hp hq => simpa only [map_add, mul_add] using! hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun r : ℝ => eval (axis z i c r) (X j))
        (c * eval (axis z i c t) (pderiv i (X j))) t := by
      by_cases h : j = i
      · subst j
        simpa [axis] using (((hasDerivAt_id' t).ofReal_comp.mul_const c).const_add (z i))
      · simpa [axis,h] using hasDerivAt_const t (z j)
    simp only [pderiv_mul, map_add, map_mul]
    rw [mul_add, ← mul_assoc c, mul_left_comm c]
    exact hp.mul hj

/-- The classical second partial derivative along a real line. -/
def secondPartial (u : (σ → ℂ) → ℂ) (z : σ → ℂ) (i : σ) (c : ℂ) :=
  deriv (deriv (fun t : ℝ => u (axis z i c t))) 0

theorem secondPartial_eval (z : σ → ℂ) (i : σ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    secondPartial (fun w => eval w P) z i c =
      c ^ 2 * eval z (pderiv i (pderiv i P)) := by
  have hh : deriv (fun r => eval (axis z i c r) P) =
      fun t => c * eval (axis z i c t) (pderiv i P) :=
    funext (fun t => (axis_deriv z i c P t).deriv)
  have h0 : axis z i c 0 = z := by ext j; simp [axis]
  unfold secondPartial
  rw [hh, ((axis_deriv z i c (pderiv i P) 0).const_mul c).deriv, h0]
  ring

variable [Fintype σ]

/-- Sum over all real axes, with an additional imaginary axis in each
complex coordinate. The argument z will lie in the mixed domain. -/
def euclideanLap (s : Finset σ) (u : (σ → ℂ) → ℂ) (z : σ → ℂ) :=
  ∑ i, (secondPartial u z i 1 + if i ∈ s then 0 else secondPartial u z i Complex.I)

theorem euclideanLap_eval (s : Finset σ) (z : σ → ℂ) (P : MvPolynomial σ ℂ) :
    euclideanLap s (fun w => eval w P) z = eval z (lap s P) := by
  unfold euclideanLap lap
  rw [map_sum, ← Finset.sum_filter_of_ne (p := fun i => i ∈ s)]
  · simp +contextual [secondPartial_eval]
  · intro i _ hi
    by_contra h
    simp [h, secondPartial_eval, Complex.I_sq] at hi

theorem lap_eq_zero_iff (s : Finset σ) (P : MvPolynomial σ ℂ) :
    lap s P = 0 ↔ ∀ z ∈ mixedDomain s, euclideanLap s (fun w => eval w P) z = 0 := by
  constructor
  · intro h z _
    rw [euclideanLap_eval, h, map_zero]
  · intro h
    apply eq_of_eval_real
    intro z hz
    rw [map_zero, ← euclideanLap_eval]
    exact h z (fun i _ => hz i)

end Derivatives
end KahlerRigidity
