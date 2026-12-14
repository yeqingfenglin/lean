import KahlerRigidity.PathMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bisectional curvature in the product coordinates of Proposition 5.1

For a product of complex lines with coefficients gᵢ depending on zᵢ alone,
the coordinate curvature formula is
Rᵢᵢ̅ᵢᵢ̅ = -gᵢ (∂ₓ² + ∂ᵧ²) log gᵢ / 4.
Here the derivatives in this formula are real derivatives. The calculation
uses this coordinate definition and does not require a general Kähler
curvature library.
-/

noncomputable section
namespace KahlerRigidity.ExampleMetric
open scoped ContDiff

/-- Coordinate coefficient of a conformal line. -/
def coefficient (lam x y : ℝ) := (1 + (x^2 + y^2)) ^ (lam - 1)

theorem coefficient_pos (lam x y : ℝ) : 0 < coefficient lam x y := by
  unfold coefficient
  positivity

theorem density_sq (lam : ℝ) (z : ℂ) : density lam ‖z‖ ^ 2 = coefficient lam z.re z.im := by
  unfold density coefficient
  rw [← Real.rpow_mul_natCast (by positivity), Complex.sq_norm, Complex.normSq_apply]
  norm_num
  ring_nf

/-- Unnormalized curvature R(z, z̄, z, z̄) of a line, in its coordinate frame. -/
def lineCurvature (g : ℝ → ℝ → ℝ) (x y : ℝ) :=
  -(g x y) * (deriv (deriv (fun t => Real.log (g t y))) x +
    deriv (deriv (fun t => Real.log (g x t))) y) / 4

private theorem first_log (lam x y : ℝ) :
    HasDerivAt (fun t => Real.log (coefficient lam t y))
      ((lam-1) * (2*x) / (1 + (x^2 + y^2))) x := by
  have h : HasDerivAt (fun t : ℝ => 1 + (t^2 + y^2)) (2*x) x := by
    simpa using ((((hasDerivAt_id' x).pow 2).add_const (y^2)).const_add (1:ℝ))
  have he (t : ℝ) : Real.log (coefficient lam t y) =
      (lam - 1) * Real.log (1 + (t^2 + y^2)) :=
    Real.log_rpow (by positivity) _
  simp_rw [he]
  rw [mul_div_assoc]
  exact (h.log (by positivity)).const_mul _

private theorem second_log (lam x y : ℝ) :
    deriv (deriv (fun t => Real.log (coefficient lam t y))) x =
      ((lam-1) * 2 * (1 + (x^2 + y^2)) - (lam-1) * (2*x) * (2*x)) /
        (1 + (x^2 + y^2))^2 := by
  have h : HasDerivAt (fun t : ℝ => 1 + (t^2 + y^2)) (2*x) x := by
    simpa using ((((hasDerivAt_id' x).pow 2).add_const (y^2)).const_add (1:ℝ))
  have hg : HasDerivAt (fun t : ℝ => (lam-1) * (2*t)) ((lam-1) * 2) x := by
    simpa using (((hasDerivAt_id' x).const_mul 2).const_mul (lam-1))
  have he : deriv (fun t => Real.log (coefficient lam t y)) =
      fun t => (lam-1) * (2*t) / (1 + (t^2 + y^2)) :=
    funext (fun t => (first_log lam t y).deriv)
  rw [he]
  exact (hg.div h (by positivity)).deriv

theorem lineCurvature_eq (lam x y : ℝ) :
    lineCurvature (coefficient lam) x y =
    coefficient lam x y * (1-lam) / (1 + (x^2 + y^2))^2 := by
  have h : (fun t => Real.log (coefficient lam x t)) =
      fun t => Real.log (coefficient lam t x) := by
    funext t
    unfold coefficient
    rw [add_comm (x^2)]
  unfold lineCurvature
  rw [h,second_log,second_log, add_comm (y^2) (x^2)]
  ring

theorem lineCurvature_pos {lam : ℝ} (hu : lam < 1) (x y : ℝ) :
    0 < lineCurvature (coefficient lam) x y := by
  rw [lineCurvature_eq]
  exact div_pos (mul_pos (coefficient_pos ..) (sub_pos.mpr hu)) (by positivity)

variable {σ : Type*} [Fintype σ]

/-- Bisectional numerator for a diagonal product of conformal complex lines. -/
def productBisectional (g : σ → ℝ → ℝ → ℝ) (z v w : σ → ℂ) :=
  ∑ i, lineCurvature (g i) (z i).re (z i).im * ‖v i‖^2 * ‖w i‖^2

/-- The first coefficient is conformal and the other factors are flat. -/
def productCoefficients (lam : ℝ) (i : Option σ) : ℝ → ℝ → ℝ :=
  i.elim (coefficient lam) (fun _ => coefficient 1)

/-- The curvature formula in Proposition 5.1(i). -/
theorem productBisectional_eq (lam : ℝ) (z v w : Option σ → ℂ) :
    productBisectional (productCoefficients lam) z v w =
    lineCurvature (coefficient lam) (z none).re (z none).im * ‖v none‖^2 * ‖w none‖^2 := by
  unfold productBisectional
  rw [Finset.sum_eq_single_of_mem none (Finset.mem_univ _)]
  · rfl
  · intro i _ hi
    cases i with
    | none => exact (hi rfl).elim
    | some i => simp [productCoefficients, lineCurvature_eq]

theorem productBisectional_nonneg {lam : ℝ} (hu : lam < 1) (z v w : Option σ → ℂ) :
    0 ≤ productBisectional (productCoefficients lam) z v w := by
  rw [productBisectional_eq]
  exact mul_nonneg (mul_nonneg (lineCurvature_pos hu _ _).le (sq_nonneg _)) (sq_nonneg _)

/-- The conformal coefficients are smooth in real coordinates. -/
theorem coefficient_smooth (lam : ℝ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℝ × ℝ => coefficient lam p.1 p.2) := by
  unfold coefficient
  apply ContDiff.rpow_const_of_ne
  · fun_prop
  · intro p
    positivity

/-- Hermitian norm squared for a diagonal product of conformal lines. -/
def productNormSq (g : σ → ℝ → ℝ → ℝ) (z v : σ → ℂ) :=
  ∑ i, g i (z i).re (z i).im * ‖v i‖^2

/-- The path integral and the curvature computation use the same metric
coefficients, including the Euclidean norm of the tail. -/
theorem speed_sq (lam : ℝ) (u : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ σ) (t : ℝ) :
    speed lam u v t ^ 2 = productNormSq (productCoefficients lam)
      (fun i => i.elim (u t) (fun j => v t j))
      (fun i => i.elim (deriv u t) (fun j => deriv v t j)) := by
  unfold productNormSq speed
  rw [Real.sq_sqrt (by positivity), mul_pow, density_sq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_option]
  simp [productCoefficients,coefficient]

section Kahler

variable [DecidableEq σ]

/-- Hermitian matrix of a diagonal product in the standard coordinates. -/
def productEntry (g : σ → ℝ → ℝ → ℝ) (z : σ → ℂ) (i j : σ) :=
  if i = j then g i (z i).re (z i).im else 0

omit [Fintype σ] in
/-- The coordinate Kähler identities for products of conformal complex lines.
The real directions 1 and I give both components of the Wirtinger identity
∂ₖ gᵢⱼ̅ = ∂ᵢ gₖⱼ̅. The equality holds for every complex direction. -/
theorem product_kahler (g : σ → ℝ → ℝ → ℝ) (z : σ → ℂ) (i j k : σ) (v : ℂ) :
    deriv (fun t : ℝ => productEntry g
      (fun l => if l = k then z l + t*v else z l) i j) 0 =
    deriv (fun t : ℝ => productEntry g
      (fun l => if l = i then z l + t*v else z l) k j) 0 := by
  by_cases h : i = k
  · subst k
    rfl
  simp [productEntry,h,Ne.symm h]

end Kahler

end KahlerRigidity.ExampleMetric
