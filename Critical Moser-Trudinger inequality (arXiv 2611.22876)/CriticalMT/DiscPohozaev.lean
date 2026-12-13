import CriticalMT.MeanField
import KEBall.Pohozaev

/-!
# The necessary mass bound on the disc

In complex dimension one the adjugate is the identity, so the normal
cofactor flux is half the outward derivative. Applying the divergence
theorem to the second Green field gives the second moment of this flux.
Completing the square at slope two gives the strict mass bound directly.

The Green field and weighted Euler computations adapt BoundaryConormal,
BoundaryMass, SecondGreen and Pohozaev in HongyuChern/KE-ball-symmetry-lean
(Apache 2.0) to the disc.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open KEBall MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators

namespace CriticalMT.MeanField

variable {u : E 1 → ℝ} {μ : ℝ}

private theorem disc_flux (u : E 1 → ℝ) {v : E 1 → ℝ} {x : E 1}
    (hv : DifferentiableAt ℝ v x) :
    (∑ i : Fin 1, ∑ j : Fin 1, star (complexCoord x i) *
      (complexHessian u x).adjugate j i * partialBar j (fun y => (v y : ℂ)) x).re =
      boundarySlope v x := by
  simpa [Matrix.adjugate_fin_one, boundarySlope] using wirtinger_flux_direction hv x

private theorem disc_normal {x : E 1} (hu : DifferentiableAt ℝ u x) :
    inner ℝ x (cofactorRealField u u x) = boundarySlope u x := by
  rw [cofactorRealField, inner_complexVectorReal]
  simpa only [cofactorVectorField, Finset.mul_sum, mul_assoc] using disc_flux u hu

/-- The normalized mass equals the first moment of the boundary slope. -/
theorem disc_first_moment (hu : IsSolution 1 μ u) :
    (∫ x in unitBall 1, equationDensity μ u x ∂volume0 1) =
      ∫ x : Sphere 1, boundarySlope u x.1 ∂sphere0 1 := by
  have hg := hu.cofactorGreen (by decide) hu.2.1
  rw [Nat.cast_one, one_mul] at hg
  refine Eq.trans ?_ (hg.trans ?_)
  · apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    dsimp only
    rw [hu.complexLaplacian_self (Metric.ball_subset_closedBall hx), hu.2.2.2.1 x hx]
    simp only [equationDensity, Nat.cast_one, one_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => disc_flux u
      ((hu.2.1.contDiffAt (Metric.sphere_subset_closedBall x.2)).differentiableAt (by simp))

/-- The second Green field for the solution and its Euler derivative. -/
private theorem disc_green (hu : IsSolution 1 μ u) :
    (∫ x in unitBall 1,
      (u x * complexLaplacian u (eulerDerivative u) x -
        eulerDerivative u x * complexLaplacian u u x) *
        (complexHessian u x).det.re ∂volume0 1) =
      -2 * ∫ x : Sphere 1, boundarySlope u x.1 ^ 2 ∂sphere0 1 := by
  obtain ⟨U, hU, hKU, huU⟩ := hu.2.1
  have hVF : ContDiffOn ℝ 1 (secondGreenField u u (eulerDerivative u)) U :=
    (secondGreenField_contDiffOn hU huU huU (eulerDerivative_contDiffOn hU huU)).of_le
      (by simp)
  have hG := integral_unitBall_divergence_normalized_of_contDiffOn (by decide) hU hKU hVF
  have hvol : (∫ x in unitBall 1,
      euclideanDivergence (secondGreenField u u (eulerDerivative u)) x ∂volume0 1) =
      2 * ∫ x in unitBall 1,
        (u x * complexLaplacian u (eulerDerivative u) x -
          eulerDerivative u x * complexLaplacian u u x) *
          (complexHessian u x).det.re ∂volume0 1 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    exact hu.secondGreenField_divergence hu.2.1 hu.2.1.eulerDerivative hx
  have hsurf : (∫ x : Sphere 1,
      inner ℝ x.1 (secondGreenField u u (eulerDerivative u) x.1) ∂sphere0 1) =
      -2 * ∫ x : Sphere 1, boundarySlope u x.1 ^ 2 ∂sphere0 1 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [secondGreenField, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hu.2.2.2.2 x.1 x.2, zero_mul,
      disc_normal ((hu.2.1.contDiffAt (Metric.sphere_subset_closedBall x.2)).differentiableAt
        (by simp))]
    unfold eulerDerivative boundarySlope
    ring
  rw [hvol, hsurf, Nat.cast_one] at hG
  linarith

/-- The Pohozaev relation on the disc with normalized area and arc length. -/
theorem disc_second_moment (hu : IsSolution 1 μ u) :
    (∫ x : Sphere 1, boundarySlope u x.1 ^ 2 ∂sphere0 1) =
      2 * ((∫ x : Sphere 1, boundarySlope u x.1 ∂sphere0 1) - μ) := by
  obtain ⟨U, hU, hKU, huU⟩ := hu.2.1
  have hfU := equationDensity_contDiffOn μ huU
  have hRuU := eulerDerivative_contDiffOn hU huU
  have huf := integrableOn_unitBall_of_contDiffOn hKU (huU.mul hfU)
  have hRuf := integrableOn_unitBall_of_contDiffOn hKU (hRuU.mul hfU)
  have huRuf := integrableOn_unitBall_of_contDiffOn hKU ((huU.mul hRuU).mul hfU)
  have hleft : (∫ x in unitBall 1,
      (u x * complexLaplacian u (eulerDerivative u) x -
        eulerDerivative u x * complexLaplacian u u x) * (complexHessian u x).det.re ∂volume0 1) =
      2 * (∫ x in unitBall 1, u x * equationDensity μ u x ∂volume0 1) -
        (∫ x in unitBall 1, u x * eulerDerivative u x * equationDensity μ u x ∂volume0 1) -
        ∫ x in unitBall 1, eulerDerivative u x * equationDensity μ u x ∂volume0 1 := by
    calc
      _ = ∫ x in unitBall 1,
          (2 * (u x * equationDensity μ u x) -
            u x * eulerDerivative u x * equationDensity μ u x -
            eulerDerivative u x * equationDensity μ u x) ∂volume0 1 := by
        apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x hx
        dsimp only
        rw [hu.complexLaplacian_eulerDerivative hx,
          hu.complexLaplacian_self (Metric.ball_subset_closedBall hx), hu.2.2.2.1 x hx]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, equationDensity, Nat.cast_one]
        ring
      _ = _ := by
        rw [integral_sub
          (f := fun x => 2 * (u x * equationDensity μ u x) -
            u x * eulerDerivative u x * equationDensity μ u x)
          ((huf.const_mul 2).sub huRuf) hRuf,
          integral_sub (huf.const_mul 2) huRuf, integral_const_mul]
  have hE := hu.weightedEulerFlux_density (by decide)
  have hD := hu.eulerFlux_density (by decide)
  rw [disc_first_moment hu, Nat.cast_one] at hD
  rw [Nat.cast_one] at hE
  rw [disc_green hu] at hleft
  linarith

/-- Completing the square gives an exact remainder in the mass inequality. -/
theorem disc_deficit (hu : IsSolution 1 μ u) :
    (∫ x in unitBall 1, equationDensity μ u x ∂volume0 1) + μ +
      (∫ x : Sphere 1, (boundarySlope u x.1 - 2) ^ 2 ∂sphere0 1) / 2 = 2 := by
  have hc := hu.2.1.boundarySlope_continuous_sphere
  have hi : Integrable (fun x : Sphere 1 => boundarySlope u x.1) (sphere0 1) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x : Sphere 1 => boundarySlope u x.1 ^ 2) (sphere0 1) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x : Sphere 1, (boundarySlope u x.1 - 2) ^ 2 ∂sphere0 1) =
      (∫ x : Sphere 1, boundarySlope u x.1 ^ 2 ∂sphere0 1) -
        4 * (∫ x : Sphere 1, boundarySlope u x.1 ∂sphere0 1) + 4 := by
    calc
      _ = ∫ x : Sphere 1, (boundarySlope u x.1 ^ 2 - 4 * boundarySlope u x.1 + 4)
          ∂sphere0 1 := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        ring
      _ = _ := by
        rw [integral_add
          (f := fun x : Sphere 1 => boundarySlope u x.1 ^ 2 - 4 * boundarySlope u x.1)
          (hi₂.sub (hi.const_mul 4)) (integrable_const (4 : ℝ)),
          integral_sub hi₂ (hi.const_mul 4), integral_const_mul]
        simp
  rw [he, disc_first_moment hu, disc_second_moment hu]
  ring

/-- A smooth solution on the disc has mass strictly below 4π. -/
theorem disc_necessary {Λ : ℝ} {u : E 1 → ℝ} (h : Solution Λ u) :
    Λ < criticalMass 1 := by
  have hs := h.2
  have hz : Z u ≠ 0 := by
    intro he
    have hp := hs.1
    rw [he, div_zero] at hp
    exact lt_irrefl _ hp
  have hd := disc_deficit hs
  unfold equationDensity at hd
  rw [integral_const_mul, show (∫ x in unitBall 1, Real.exp (-u x) ∂volume0 1) = Z u from rfl,
    div_mul_cancel₀ _ hz, pow_one] at hd
  have hnn : 0 ≤ ∫ x : Sphere 1, (boundarySlope u x.1 - 2) ^ 2 ∂sphere0 1 :=
    integral_nonneg fun _ => sq_nonneg _
  have hlt : Λ / (2 * Real.pi) < 2 := by
    have hp := hs.1
    rw [pow_one] at hp
    linarith
  have hΛ := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hlt
  unfold criticalMass
  rw [pow_one, Nat.cast_one]
  linarith

/-- Sharp existence interval in all positive complex dimensions. -/
theorem existence_iff_of_pos {n : ℕ} {Λ : ℝ} (hn : 0 < n) :
    (∃ u : E n → ℝ, Solution Λ u) ↔ 0 < Λ ∧ Λ < criticalMass n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
  · subst n
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨hu.1, disc_necessary hu⟩
    · rintro ⟨hΛ, hlt⟩
      exact ⟨_, explicit_solution hn hΛ hlt⟩
  exact existence_iff h

end CriticalMT.MeanField
