import PshLines.TestLeviPairing
import InteriorCMA.RadialFlux

/-!
# Commuting directional derivatives and the Laplacian

For a smooth compactly supported function the integrated squared Hilbert–Schmidt
norm of its Hessian equals the integrated squared Laplacian. This gives the
sharp directional estimate needed to solve a local Poisson equation by duality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Metric Set MeasureTheory TopologicalSpace Filter PshLines Laplacian InnerProductSpace
open scoped Topology ContDiff ENNReal Distributions RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)

namespace PDEWeak.RoughPoisson

namespace Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {φ ψ : E → ℝ}

/-- The derivative in a constant direction. -/
def d (a : E) (φ : E → ℝ) (x : E) : ℝ := fderiv ℝ φ x a

theorem smooth (hφ : ContDiff ℝ ∞ φ) (a : E) : ContDiff ℝ ∞ (d a φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact (hφ : HasCompactSupport φ) (a : E) : HasCompactSupport (d a φ) :=
  hφ.fderiv_apply ℝ a

theorem d2 (hφ : ContDiff ℝ ∞ φ) (a b : E) :
    d a (d b φ) = fun x => fderiv ℝ (fderiv ℝ φ) x a b := by
  funext x
  exact (fderiv_fderiv_apply_eq_realHessian (contDiff_infty.mp hφ 2) x a b).trans
    (realHessian_eq_fderiv φ x a b)

theorem swap (hφ : ContDiff ℝ ∞ φ) (a b : E) :
    d a (d b φ) = d b (d a φ) := by
  rw [d2 hφ, d2 hφ]
  funext x
  exact (contDiff_infty.mp hφ 2).contDiffAt.isSymmSndFDerivAt (by simp) a b

private theorem swap₂ (hφ : ContDiff ℝ ∞ φ) (a b : E) :
    d a (d a (d b φ)) = d b (d a (d a φ)) := by
  rw [swap hφ a b, swap (smooth hφ a) a b]

variable [FiniteDimensional ℝ E]
local notation "e" => stdOrthonormalBasis ℝ E

theorem lap (hφ : ContDiff ℝ ∞ φ) :
    Δ φ = fun x => ∑ i, d (e i) (d (e i) φ) x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d2 hφ, iteratedFDeriv_two_apply]
  rfl

private theorem smooth_lap (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (Δ φ) := by
  rw [lap hφ]
  exact ContDiff.sum fun _ _ => smooth (smooth hφ _) _

private theorem lap_d (hφ : ContDiff ℝ ∞ φ) (a : E) :
    Δ (d a φ) = d a (Δ φ) := by
  rw [lap (smooth hφ a), lap hφ]
  funext x
  have hd (i) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (d (e i) (d (e i) φ)) x :=
    (smooth (smooth hφ _) _).differentiable (by simp) x
  simp_rw [swap₂ hφ _ a]
  unfold d at hd ⊢
  rw [fderiv_fun_sum hd, sum_apply]

theorem lap_d2 (hφ : ContDiff ℝ ∞ φ) (a b : E) :
    Δ (fun x => fderiv ℝ (fderiv ℝ φ) x a b) =
      fun x => fderiv ℝ (fderiv ℝ (Δ φ)) x a b := by
  rw [← d2 hφ, lap_d (smooth hφ b), lap_d hφ, d2 (smooth_lap hφ)]

private theorem linear_sq_le (F : E →L[ℝ] ℝ) (v : E) :
    F v ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, F (e i) ^ 2 := by
  have h := congrArg F ((e).sum_repr' v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ⟪e i, v⟫) (fun i => F (e i))
  rw [h, (e).sum_sq_inner_right] at g
  exact g

private theorem hessian_sq_le (hφ : ContDiff ℝ ∞ φ) (a b x : E) :
    (d a (d b φ) x) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 *
      ∑ i, ∑ j, (d (e i) (d (e j) φ) x) ^ 2 := by
  simp_rw [d2 hφ]
  rw [mul_pow, mul_assoc, Finset.mul_sum]
  refine (linear_sq_le ((fderiv ℝ (fderiv ℝ φ) x).flip b) a).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    linear_sq_le (fderiv ℝ (fderiv ℝ φ) x (e i)) b) (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

private theorem ibp (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (a : E) :
    (∫ x, φ x * d a ψ x) = -∫ x, d a φ x * ψ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := a) (f := φ) (g := ψ)
    (((smooth hφ a).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (compact hc a).mul_right)
    ((hφ.continuous.mul (smooth hψ a).continuous).integrable_of_hasCompactSupport hc.mul_right)
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hψ.differentiable (by simp) x)

private theorem integral_d2 (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (a b : E) :
    (∫ x, (d a (d b φ) x) ^ 2) = ∫ x, d a (d a φ) x * d b (d b φ) x := by
  have h := ibp (smooth hφ b) (compact hc b) (smooth (smooth hφ b) a) a
  rw [swap₂ hφ, ibp (smooth hφ b) (compact hc b) (smooth (smooth hφ a) a) b,
    neg_inj] at h
  simp_rw [sq, mul_comm (d a (d a φ) _)]
  exact h.symm

private theorem int_sq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (a b : E) : Integrable (fun x => (d a (d b φ) x) ^ 2) := by
  simp_rw [sq]
  exact ((smooth (smooth hφ b) a).continuous.mul
    (smooth (smooth hφ b) a).continuous).integrable_of_hasCompactSupport
      (compact (compact hc b) a).mul_right

/-- The integrated Euclidean Hessian identity. -/
theorem integral_sq (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, ∑ i, ∑ j, (d (e i) (d (e j) φ) x) ^ 2) = ∫ x, (Δ φ x) ^ 2 := by
  have hi (a b : E) : Integrable (fun x => d a (d a φ) x * d b (d b φ) x) :=
    ((smooth (smooth hφ a) a).continuous.mul
      (smooth (smooth hφ b) b).continuous).integrable_of_hasCompactSupport
        (compact (compact hc a) a).mul_right
  rw [lap hφ]
  simp_rw [sq (∑ _, _), Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => int_sq hφ hc _ _)),
      integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => hi _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => int_sq hφ hc _ _),
      integral_finsetSum _ (fun _ _ => hi _ _)]
  exact Finset.sum_congr rfl fun j _ => integral_d2 hφ hc _ _

/-- Directional Calderón–Zygmund estimate in the Hilbert case. -/
theorem estimate (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a b : E) :
    (∫ x, (fderiv ℝ (fderiv ℝ φ) x a b) ^ 2) ≤
      (‖a‖ * ‖b‖) ^ 2 * ∫ x, (Δ φ x) ^ 2 := by
  rw [← integral_sq hφ hc, ← integral_const_mul]
  have hi := integral_mono_of_nonneg
    (μ := (volume : Measure E)) (Eventually.of_forall fun x => sq_nonneg (d a (d b φ) x))
    ((integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
      int_sq hφ hc _ _))).const_mul _) (Eventually.of_forall (hessian_sq_le hφ a b))
  simpa only [d2 hφ] using hi

end Energy

/-- The directional Hessian commutes with the Euclidean Laplacian. -/
theorem commute {n : ℕ} {φ : ComplexModel n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (a b : ComplexModel n) :
    Δ (fun x => fderiv ℝ (fderiv ℝ φ) x a b) =
      fun x => fderiv ℝ (fderiv ℝ (Δ φ)) x a b :=
  Energy.lap_d2 hφ a b

end PDEWeak.RoughPoisson
