import KahlerRigidity.CheegerColding.WeakMean
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# From the distributional Laplace equation to radial tests

Every radial test used for the mean-value theorem is the ordinary
Euclidean Laplacian of a smooth compactly supported potential. This
connects weak convergence arguments to the scalar polynomial theorem.
-/

noncomputable section

namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric Set Laplacian InnerProductSpace MvPolynomial
open scoped ContDiff RealInnerProductSpace

variable {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → ℂ}
local notation "Y" => EuclideanSpace ℝ (Fin k)

/-- The Euclidean distributional harmonic equation for a continuous function. -/
def DistributionalHarmonic (F : Y → ℂ) : Prop :=
  Continuous F ∧ ∀ ψ : Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ t : Y, (Δ ψ) t • F t) = 0

variable {φ : ℝ → ℝ} {R : ℝ}

private theorem radial_laplacian {ψ : Y → ℝ} (x : Y)
    (hφ : ContDiff ℝ ∞ φ)
    (hψ : fderiv ℝ ψ = fun t => φ (R^2 * ‖t-x‖^2) • innerSL ℝ (t-x)) :
    ∀ t, (Δ ψ) t = radialTest φ R (t-x) := by
  intro t
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let u := R^2 * ‖t-x‖^2
  have hsub := hasFDerivAt_sub_const (𝕜 := ℝ) (x := t) x
  have h₁ := ((contDiff_infty_iff_deriv.mp hφ).1 u).hasDerivAt.comp_hasFDerivAt t
    (hsub.norm_sq.const_mul (R^2))
  have h₂ := (innerSL ℝ (E := Y)).hasFDerivAt.comp t hsub
  have hd (i : Fin k) : iteratedFDeriv ℝ 2 ψ t ![b i, b i] =
      φ u + (2 * R^2 * deriv φ u) * ⟪t-x,b i⟫^2 := by
    rw [iteratedFDeriv_two_apply, hψ]
    have he := (h₁.smul h₂).fderiv
    change fderiv ℝ (fun y => φ (R^2 * ‖y-x‖^2) • innerSL ℝ (y-x)) t = _ at he
    rw [he]
    change φ u * ⟪b i, b i⟫ +
      (deriv φ u * (R^2 * (2 • ⟪t-x, b i⟫))) * ⟪t-x, b i⟫ =
      φ u + (2 * R^2 * deriv φ u) * ⟪t-x,b i⟫^2
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, two_smul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b]
  simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold radialTest u
  ring

/-- Primitive of a smooth radial profile with the constant chosen to vanish
outside the ball of radius `1/R`. -/
theorem exists_radial_potential (x : Y) (hr : 0 < R)
    (hφ : ContDiff ℝ ∞ φ) (hφ₀ : ∀ u : ℝ, 1 ≤ u → φ u = 0) :
    ∃ ψ : Y → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∀ t, (Δ ψ) t = radialTest φ R (t-x) := by
  let H := fun u : ℝ => ∫ s in (1 : ℝ)..u, φ s
  have hh (u : ℝ) : HasDerivAt H (φ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
      hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hh x).differentiableAt,
      by rw [show deriv H = φ from funext fun x => (hh x).deriv]; exact hφ⟩
  have hz (u : ℝ) (hu : 1 ≤ u) : H u = 0 := by
    unfold H
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hφ₀ _ hs.1.le
  let ψ := fun t : Y => (2*R^2)⁻¹ * H (R^2 * ‖t-x‖^2)
  have hc : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (hH.comp (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)))
  refine ⟨ψ,hc,?_,radial_laplacian x hφ ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall x (1/R))
    intro t ht
    simp only [mem_closedBall,dist_eq_norm_sub,not_le] at ht
    have ht' := (div_lt_iff₀ hr).mp ht
    have h₁ : 1 ≤ R^2 * ‖t-x‖^2 := by rw [← mul_pow,mul_comm]; nlinarith
    simp [ψ,hz _ h₁]
  · funext t
    have hs := hasFDerivAt_sub_const (𝕜 := ℝ) (x := t) x
    have h₁ := (hh _).comp_hasFDerivAt t (hs.norm_sq.const_mul (R^2))
    have he := (h₁.const_mul (2*R^2)⁻¹).fderiv
    refine he.trans ?_
    apply ContinuousLinearMap.ext
    intro y
    simp [two_smul]
    field_simp
    ring

theorem DistributionalHarmonic.radial (h : DistributionalHarmonic F) : RadialWeakHarmonic F := by
  refine ⟨h.1, fun x R hr φ hφ hs => ?_⟩
  obtain ⟨ψ,hψ,hc,he⟩ := exists_radial_potential x hr hφ hs
  have hh := h.2 ψ hψ hc
  rw [← integral_sub_left_eq_self _ volume x] at hh
  simpa [he, radialTest, sub_right_comm x _ x] using hh

theorem DistributionalHarmonic.ballMean (h : DistributionalHarmonic F) : BallMeanValue F :=
  h.radial.ballMean

theorem DistributionalHarmonic.polynomial {d : ℕ} (h : DistributionalHarmonic F)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M * (2 + ‖x‖)^d) :
    ∃ P : MvPolynomial (Fin k) ℂ, P.totalDegree ≤ d ∧
      ∀ x : Y, eval (fun j => (x j : ℂ)) P = F x :=
  h.ballMean.polynomial hg

end KahlerRigidity.CheegerColding
