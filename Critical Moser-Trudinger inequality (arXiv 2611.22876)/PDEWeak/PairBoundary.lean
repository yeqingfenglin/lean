import PDEWeak.PairInterior
import KEBall.MoserTrudingerGibbsBoundaryLimit

/-!
# Rotation estimates for independent Gibbs pairs

Adapted from the KE-ball modules MoserTrudingerGibbsBoundaryPower and
MoserTrudingerGibbsBoundaryLimit (Apache 2.0). We retain the quotient
bound from the source barrier when passing to a first derivative limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

open Filter InnerProductSpace Matrix MeasureTheory Metric Set KEBall KEBall.MoserTrudinger
open scoped ComplexOrder ContDiff NNReal Topology

namespace PDEWeak.PairFamily
variable {n : ℕ} {γ B D : ℝ} {src dst : ℕ → E n → ℝ}

private theorem rotation_family (f : PairFamily γ B D src dst) (hn : 2 ≤ n) {G N : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 < D) (hG : 0 ≤ G) (hN : 0 ≤ N)
    (hz : ∀ j x, x ∈ unitSphere n → dst j x = 0)
    (hGrad : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (src j) x‖ ≤ G) :
    ∃ α C Q : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧
      ∀ (j : ℕ) (T : E n →L[ℝ] E n), (∀ y, T (J y) = J (T y)) →
        ∀ (M : Matrix (Fin n) (Fin n) ℂ), (∀ y, complexCoord (T y) = M *ᵥ complexCoord y) →
          Mᴴᵀ = -Mᵀ → (∀ x ∈ unitSphere n, inner ℝ x (T x) = 0) → ‖T‖ ≤ N →
          (∀ x ∈ unitBall n, |fderiv ℝ (dst j) x (T x) / dirichletBoundaryDistanceProxy x| ≤ Q) ∧
          ∀ p ∈ unitSphere n, ∀ R₀ : ℝ, 0 < R₀ → R₀ ≤ 1 →
            ∀ r : ℝ, 0 < r → r ≤ R₀ →
              dirichletBoundaryOscillation
                (fun x => fderiv ℝ (dst j) x (T x) / dirichletBoundaryDistanceProxy x) p r ≤
                (C * (256 / R₀ : ℝ) ^ α) * r ^ α := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  obtain ⟨a, b, ha, hb, hDensity⟩ := exists_power_density_bounds_of_bounded_family hn0 hγ
    (fun j => (f.input j).continuous.continuousOn) f.bound
  obtain ⟨c, K, hc, hK, hCoeff⟩ := f.cofactors hn0 hγ hD
  let S : ℝ := b ^ n * (γ * G) * N
  let Q : ℝ := S / (2 * n * c)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨α, C, hα0, hα1, hC, hPower⟩ :=
    exists_uniform_dirichlet_boundary_quotient_power_decay hn hc hK.le hS hQ
  refine ⟨α, C, Q, hα0, hα1, hC, ?_⟩
  intro j T hTJ M hTM hM hTan hTN
  let q : E n → ℝ := fun x => fderiv ℝ (dst j) x (T x)
  have huN : SmoothNear (closedUnitBall n) (dst j) :=
    ⟨univ, isOpen_univ, subset_univ _, (f.output j).contDiffOn⟩
  have hfN : SmoothNear (closedUnitBall n) (gibbsDensity γ (src j)) :=
    ⟨univ, isOpen_univ, subset_univ _,
      (((contDiff_const.mul (f.input j)).exp).div_const _).contDiffOn⟩
  have hq : SmoothNear (closedUnitBall n) q := smoothNear_dirichlet_linearFieldDerivative huN T
  have hq0 (x : E n) (hx : x ∈ unitSphere n) : q x = 0 :=
    dirichlet_linearFieldDerivative_zero_on_sphere huN (hz j) T hTan hx
  have hLog (x : E n) (hx : x ∈ unitBall n) :
      ‖fderiv ℝ (fun y => Real.log (gibbsDensity γ (src j) y)) x‖ ≤ γ * G := by
    rw [fderiv_log_gibbsDensity hn0 γ (f.input j), norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (hGrad j x (ball_subset_closedBall hx)) hγ
  have hSource (x : E n) (hx : x ∈ unitBall n) :
      |dirichletBilinearContraction (EuclideanSpace.basisFun (Fin (2 * n)) ℝ)
        (dirichletCofactorOperator (dst j) x) (realHessian q x)| ≤ S := by
    rw [← dirichletCofactorOfMatrix_complexHessian]
    have h := abs_dirichlet_rotation_cofactor_source_le huN hfN (f.positive j) (f.equation j)
      T hTJ M hTM hM (pow_pos hb n).le (mul_nonneg hγ hG)
      (fun y hy => (hDensity j y (ball_subset_closedBall hy)).2) hLog hx
    exact h.trans (mul_le_mul_of_nonneg_left hTN (by positivity))
  have hSym (x : E n) (hx : x ∈ unitBall n) :
      (dirichletCofactorOperator (dst j) x).toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (dirichletCofactorOperator (dst j) x v) w =
      inner ℝ v (dirichletCofactorOperator (dst j) x w)
    rw [← real_inner_comm v (dirichletCofactorOperator (dst j) x w)]
    simpa only [dirichletCofactorOfMatrix_complexHessian] using
      (dirichletCofactorOfMatrix_symmetric (f.positive j x hx).isHermitian v w)
  have hEll (x : E n) (hx : x ∈ unitBall n) :=
    (hCoeff j x (ball_subset_closedBall hx)).2
  have hBound : ∀ x ∈ unitBall n, |q x / dirichletBoundaryDistanceProxy x| ≤ Q :=
    abs_dirichlet_boundary_quotient_le_of_source hn0 hc hS hSym hEll hq hq0 hSource
  refine ⟨hBound, ?_⟩
  exact hPower (dst j) huN (f.positive j)
    (fun x hx => (hCoeff j x (ball_subset_closedBall hx)).1) hEll q hq hq0 hBound hSource

/-- The boundary modulus passes to every closed-ball uniform limit of gradients. -/
theorem rotation_limit (f : PairFamily γ B D src dst) (hn : 2 ≤ n) {G : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 < D) (hG : 0 ≤ G)
    (hz : ∀ j x, x ∈ unitSphere n → dst j x = 0)
    (hGrad : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (src j) x‖ ≤ G)
    {ι : ℕ → ℕ} {Dw : E n → E n →L[ℝ] ℝ}
    (hDU : TendstoUniformlyOn (fun j => fderiv ℝ (dst (ι j))) Dw atTop (closedUnitBall n)) :
    HasDirichletRotationBoundaryPower Dw := by
  obtain ⟨α, C, Q, hα, hα1, hC, hPower⟩ :=
    f.rotation_family hn hγ hD hG (by norm_num : (0 : ℝ) ≤ 3) hz hGrad
  refine ⟨α, C * (256 : ℝ) ^ α, hα, hα1, by positivity, ?_⟩
  intro T hTJ A hTA hA hTan hT p hp r hr hr1
  have hBound (j : ℕ) := (hPower (ι j) T hTJ A hTA hA hTan hT).1
  have hLim (x : E n) (hx : x ∈ unitBall n) :
      Tendsto (fun j => fderiv ℝ (dst (ι j)) x (T x) / dirichletBoundaryDistanceProxy x)
        atTop (𝓝 (Dw x (T x) / dirichletBoundaryDistanceProxy x)) := by
    have h := hDU.tendsto_at (ball_subset_closedBall hx)
    exact (((ContinuousLinearMap.apply ℝ ℝ (T x)).continuous.tendsto (Dw x)).comp h).div_const _
  apply dirichletBoundaryOscillation_le_of_pointwise_limit hBound hLim hp hr
  intro j
  simpa only [div_one] using
    (hPower (ι j) T hTJ A hTA hA hTan hT).2 p hp 1 zero_lt_one le_rfl r hr hr1

end PDEWeak.PairFamily
