import KahlerRigidity.PaperStatementsOrder
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Taylor coefficients and ordinary higher derivatives

The Taylor polynomial of a fixed weight comes from the diagonal of a
multilinear form. Differentiating its diagonal symmetrizes the form.
This yields a vanishing criterion without assuming that the original
power series uses symmetric coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open MvPolynomial Filter
open scoped ContDiff Topology

namespace KahlerRigidity.AnalyticCoordinates

variable {n : ℕ} {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} (c : AnalyticCoordinates (Fin n) A p)

open private eval_piece hasSeries series piece from KahlerRigidity.Taylor

/-- All coefficients of weight k vanish exactly when the ordinary
complex differential of order k vanishes. This includes k = 0. -/
theorem taylor_weight_iff (f : A) (k : ℕ) :
    (∀ b, weight b = k → c.taylor b f = 0) ↔
      iteratedFDeriv ℂ k (f.val ∘ c.param) 0 = 0 := by
  obtain ⟨r,hr⟩ := hasSeries c f
  constructor
  · intro h
    have he : piece c f k = 0 := by
      ext b
      rw [coeff_zero]
      by_cases hb : weight b = k
      · subst k
        exact h b rfl
      exact (c.homogeneous f k).coeff_eq_zero hb
    have hz : (fun z => series c f k (fun _ => z)) = (0 : (Fin n → ℂ) → ℂ) := by
      funext z
      rw [← eval_piece,he,map_zero]
      rfl
    ext v
    rw [hr.iteratedFDeriv_eq_sum_of_completeSpace v,
      ← (series c f k).iteratedFDeriv_comp_diagonal 0 v,hz]
    simp
  intro h b hb
  have hp : piece c f k = 0 := by
    apply MvPolynomial.funext
    intro z
    have he := hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin k => z)
    rw [h,zero_apply,Finset.sum_const] at he
    rw [map_zero,eval_piece]
    have hcard : (↑(Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr Finset.univ_nonempty).ne'
    rw [nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hcard
  change coeff b (piece c f (weight b)) = 0
  rw [hb,hp,coeff_zero]

/-- Complex and real derivatives of a holomorphic germ are related by
restriction of scalars. Applying real and imaginary parts detects zero. -/
theorem taylor_weight_iff_real (f : A) (k : ℕ) :
    (∀ b, weight b = k → c.taylor b f = 0) ↔
      iteratedFDeriv ℝ k ((fun y => (f.val y).re) ∘ c.param) 0 = 0 ∧
      iteratedFDeriv ℝ k ((fun y => (f.val y).im) ∘ c.param) 0 = 0 := by
  rw [c.taylor_weight_iff]
  let F := f.val ∘ c.param
  have hc : ContDiffAt ℂ k F 0 := (c.analytic f).contDiffAt
  have hr : ContDiffAt ℝ k F 0 := hc.restrict_scalars ℝ
  change iteratedFDeriv ℂ k F 0 = 0 ↔
    iteratedFDeriv ℝ k (Complex.reCLM ∘ F) 0 = 0 ∧
    iteratedFDeriv ℝ k (Complex.imCLM ∘ F) 0 = 0
  rw [Complex.reCLM.iteratedFDeriv_comp_left hr le_rfl,
    Complex.imCLM.iteratedFDeriv_comp_left hr le_rfl,
    ← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ),Function.comp_apply]
  constructor
  · intro h
    rw [h]
    constructor <;> apply ContinuousMultilinearMap.ext <;> intro v <;> rfl
  rintro ⟨h₁,h₂⟩
  apply ContinuousMultilinearMap.ext
  intro v
  apply Complex.ext
  · exact DFunLike.congr_fun h₁ v
  · exact DFunLike.congr_fun h₂ v

end KahlerRigidity.AnalyticCoordinates
