import KEBall.MoserTrudingerGibbsRealHessianHolder

/-!
# Interior estimates for independent Gibbs pairs

Adapted from the KE-ball modules MoserTrudingerGibbsCofactorUniform,
MoserTrudingerGibbsRealHessianHarnack and MoserTrudingerGibbsRealHessianHolder
(Apache 2.0). Here each input is paired with its own output. There is no
recurrence between indices and no subcriticality or energy hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1400000

open InnerProductSpace MeasureTheory Metric Set KEBall KEBall.MoserTrudinger
open scoped ComplexOrder ContDiff NNReal

namespace PDEWeak

variable {n : ℕ}

/-- Each output solves the smooth Dirichlet equation with the density
of the corresponding input. The boundary data are used separately. -/
structure PairFamily (γ B D : ℝ) (src dst : ℕ → E n → ℝ) : Prop where
  input : ∀ j, ContDiff ℝ ∞ (src j)
  output : ∀ j, ContDiff ℝ ∞ (dst j)
  positive : ∀ j x, x ∈ unitBall n → (complexHessian (dst j) x).PosDef
  equation : ∀ j x, x ∈ unitBall n → (complexHessian (dst j) x).det.re = gibbsDensity γ (src j) x
  bound : ∀ j x, x ∈ closedUnitBall n → -B ≤ src j x ∧ src j x ≤ 0
  trace : ∀ j x, x ∈ closedUnitBall n → (complexHessian (dst j) x).trace.re ≤ D

namespace PairFamily
variable {γ B D : ℝ} {src dst : ℕ → E n → ℝ}

/-- Cofactor ellipticity follows from the input amplitude and the output trace. -/
theorem cofactors (f : PairFamily γ B D src dst) (hn : 0 < n) (hγ : 0 ≤ γ) (hD : 0 < D) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ j x, x ∈ closedUnitBall n →
      ‖dirichletCofactorOperator (dst j) x‖ ≤ K ∧
      ∀ v : E n, c * ‖v‖ ^ 2 ≤ inner ℝ (dirichletCofactorOperator (dst j) x v) v := by
  obtain ⟨a, b, ha, hb, hDensity⟩ := exists_power_density_bounds_of_bounded_family hn hγ
    (fun j => (f.input j).continuous.continuousOn) f.bound
  refine ⟨a ^ n * (D⁻¹ / 4), b ^ n * ((a ^ n / D ^ (n - 1))⁻¹ / 4),
    by positivity, by positivity, ?_⟩
  intro j x hx
  have hNear : SmoothNear (closedUnitBall n) (dst j) :=
    ⟨univ, isOpen_univ, subset_univ _, (f.output j).contDiffOn⟩
  have hDensityNear : SmoothNear (closedUnitBall n) (gibbsDensity γ (src j)) :=
    ⟨univ, isOpen_univ, subset_univ _, (((contDiff_const.mul (f.input j)).exp).div_const _).contDiffOn⟩
  exact dirichletCofactorOperator_bounds_of_det_trace hNear hDensityNear
    (f.positive j) (f.equation j) ha hb hD (hDensity j) (f.trace j) hx

/-- A common averaged Harnack inequality for every directional defect. -/
private theorem defect_harnack (f : PairFamily γ B D src dst) (hn : 2 ≤ n) {E₀ : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 < D) (hE₀ : 0 ≤ E₀)
    (hHess : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (src j) x‖ ≤ E₀) :
    ∃ c C S : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 ≤ S ∧
      ∀ (j : ℕ) (v : E n) (M : ℝ) (x₀ : E n) (R : ℝ),
        0 < R → closedBall x₀ R ⊆ unitBall n →
        (∀ x ∈ ball x₀ R, realHessian (dst j) x v v ≤ M) →
        ∀ y ∈ ball x₀ (R / 4),
          (∫ x, M - realHessian (dst j) x v v
            ∂dirichletBallProbability x₀ (R / 4)) ≤
              C * (M - realHessian (dst j) y v v +
                (S * ‖v‖ ^ 2) / (4 * n * c) * R ^ 2) := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, b, ha, hb, hDensity⟩ := exists_power_density_bounds_of_bounded_family hn0 hγ
    (fun j => (f.input j).continuous.continuousOn) f.bound
  obtain ⟨c, K, hc, hK, hCoeff⟩ := f.cofactors hn0 hγ hD
  obtain ⟨C, hC, hHarnack⟩ := exists_uniform_smooth_cofactor_source_average_harnack hn hc hK.le
  let S : ℝ := γ * b ^ n * E₀
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨c, C, S, hc, hC, hS, ?_⟩
  intro j v M x₀ R hR hBall hM y hy
  let q : E n → ℝ := fun x => M - realHessian (dst j) x v v
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub
    (((((f.output j).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const)
  apply hHarnack (dst j)
    ⟨univ, isOpen_univ, subset_univ _, (f.output j).contDiffOn⟩ (f.positive j)
    (fun x hx => (hCoeff j x (ball_subset_closedBall hx)).1)
    (fun x hx => (hCoeff j x (ball_subset_closedBall hx)).2)
    q ⟨univ, isOpen_univ, subset_univ _, hq.contDiffOn⟩ (S * ‖v‖ ^ 2)
    (mul_nonneg hS (sq_nonneg _)) ?_ x₀ R hR hBall
    (fun x hx => sub_nonneg.mpr (hM x hx)) y hy
  intro x hx
  exact gibbs_realHessian_defect_cofactor_source_bound hn0 hγ (pow_pos hb n).le hE₀
    (f.output j) (f.input j) (f.positive j) (f.equation j)
    (fun z hz => (hDensity j z (ball_subset_closedBall hz)).2)
    (fun z hz => hHess j z (ball_subset_closedBall hz)) M v hx

/-- Scaled Hölder estimate for the output Hessians, uniform over the pairs. -/
theorem hessian_holder (f : PairFamily γ B D src dst) (hn : 2 ≤ n) {G E₁ : ℝ}
    (hγ : 0 ≤ γ) (hD : 0 < D) (hG : 0 ≤ G) (hE₁ : 0 ≤ E₁)
    (hGrad : ∀ j x, x ∈ closedUnitBall n → ‖fderiv ℝ (src j) x‖ ≤ G)
    (hSrc : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (src j) x‖ ≤ E₁)
    (hHess : ∀ j x, x ∈ closedUnitBall n → ‖realHessian (dst j) x‖ ≤ E₁) :
    ∃ α K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ K ∧
      ∀ j (x₀ : E n) (R : ℝ), 0 < R → R ≤ 1 → closedBall x₀ (2 * R) ⊆ unitBall n →
        ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
          ‖realHessian (dst j) x - realHessian (dst j) y‖ ≤
            (K * (8 / R : ℝ) ^ α) * ‖x - y‖ ^ α := by
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  let : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨a, b, ha, hb, hDensity⟩ := exists_power_density_bounds_of_bounded_family hn0 hγ
    (fun j => (f.input j).continuous.continuousOn) f.bound
  obtain ⟨c₀, K₀, hc₀, hK₀, hCoeff⟩ := f.cofactors hn0 hγ hD
  obtain ⟨m, v, l, U, hl, hU, hBasis, hPairs, hRep⟩ :=
    exists_dirichlet_uniform_positive_frame (EuclideanSpace.basisFun (Fin (2 * n)) ℝ)
      (B := K₀) hc₀
  obtain ⟨c, H, S, hc, hH, hS, hHarnack⟩ :=
    f.defect_harnack hn hγ hD hE₁ hSrc
  let q : ℕ → Fin m → E n → ℝ := fun j i x =>
    realHessian (dst j) x (v i) (v i)
  have hq (j : ℕ) (i : Fin m) : ContinuousOn (q j i) (closedUnitBall n) :=
    ((((((f.output j).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).clm_apply
      contDiff_const).continuous).continuousOn
  have hLip (j : ℕ) : LipschitzOnWith (⟨G, hG⟩ : ℝ≥0) (src j) (closedUnitBall n) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ (convex_closedBall (0 : E n) 1)
    · intro x _
      exact (f.input j).differentiable (by simp) x
    · intro x hx
      exact_mod_cast hGrad j x hx
  let E₀ : ℝ := b ^ n * (γ * G)
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hPair : ∀ j x, x ∈ unitBall n → ∀ y, y ∈ unitBall n →
      ∃ β : Fin m → ℝ, (∀ i, l ≤ β i ∧ β i ≤ U) ∧
        (∑ i : Fin m, β i * (q j i x - q j i y)) ≤ E₀ * dist x y := by
    intro j x hx y hy
    have hCoeffX := hCoeff j x (ball_subset_closedBall hx)
    have hSym : (dirichletCofactorOperator (dst j) x).toLinearMap.IsSymmetric := by
      intro w z
      change inner ℝ (dirichletCofactorOperator (dst j) x w) z =
        inner ℝ w (dirichletCofactorOperator (dst j) x z)
      rw [← real_inner_comm w (dirichletCofactorOperator (dst j) x z)]
      simpa only [dirichletCofactorOfMatrix_complexHessian] using
        (dirichletCofactorOfMatrix_symmetric (f.positive j x hx).isHermitian w z)
    obtain ⟨β, hβ, hFrame⟩ := hRep (dirichletCofactorOperator (dst j) x)
      ⟨hSym, hCoeffX.2, hCoeffX.1⟩
    have hxP : (complexHessianOfRealBilinear (realHessian (dst j) x)).PosDef := by
      rw [complexHessianOfRealBilinear_eq ((f.output j).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
      exact f.positive j x hx
    have hyP : (complexHessianOfRealBilinear (realHessian (dst j) y)).PosDef := by
      rw [complexHessianOfRealBilinear_eq ((f.output j).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))]
      exact f.positive j y hy
    have hFrame' : dirichletCofactorOfMatrix
        (complexHessianOfRealBilinear (realHessian (dst j) x)) =
          ∑ i : Fin m, β i • rankOne ℝ (v i) (v i) := by
      rw [complexHessianOfRealBilinear_eq ((f.output j).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
        dirichletCofactorOfMatrix_complexHessian]
      exact hFrame
    have hLinear := dirichlet_directional_logdet_comparison
      (realHessian (dst j) x) (realHessian (dst j) y)
      hxP hyP v β hFrame'
    simp only [complexHessianOfRealBilinear_eq ((f.output j).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
      f.equation j x hx, f.equation j y hy] at hLinear
    have hDiff : |Real.log (gibbsDensity γ (src j) x) -
        Real.log (gibbsDensity γ (src j) y)| ≤ (γ * G) * dist x y := by
      rw [log_gibbsDensity_eq hn0 γ (f.input j).continuous.continuousOn,
        log_gibbsDensity_eq hn0 γ (f.input j).continuous.continuousOn]
      have he : (-γ) * src j x - Real.log (normalizingIntegral γ (src j)) -
          ((-γ) * src j y - Real.log (normalizingIntegral γ (src j))) =
            (-γ) * (src j x - src j y) := by ring
      rw [he, abs_mul, abs_neg, abs_of_nonneg hγ]
      have hL := (hLip j).dist_le_mul x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
      have hL' : |src j x - src j y| ≤ G * dist x y := by
        simpa only [Real.dist_eq, NNReal.coe_mk] using! hL
      exact (mul_le_mul_of_nonneg_left hL' hγ).trans_eq (mul_assoc _ _ _).symm
    have hPos : 0 ≤ gibbsDensity γ (src j) x :=
      (pow_pos ha n).le.trans (hDensity j x (ball_subset_closedBall hx)).1
    refine ⟨β, hβ, hLinear.trans ?_⟩
    calc
      _ ≤ gibbsDensity γ (src j) x *
          |Real.log (gibbsDensity γ (src j) x) - Real.log (gibbsDensity γ (src j) y)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hPos
      _ ≤ b ^ n * ((γ * G) * dist x y) := mul_le_mul
        (hDensity j x (ball_subset_closedBall hx)).2 hDiff (abs_nonneg _) (pow_pos hb n).le
      _ = _ := by dsimp [E₀]; ring
  let A : ℝ := ∑ i : Fin m, (S * ‖v i‖ ^ 2) / (4 * n * c)
  have hAi (i : Fin m) : 0 ≤ (S * ‖v i‖ ^ 2) / (4 * n * c) := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hAi i
  have hAiA (i : Fin m) : (S * ‖v i‖ ^ 2) / (4 * n * c) ≤ A :=
    Finset.single_le_sum (fun k _ => hAi k) (Finset.mem_univ i)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hAvg : ∀ j i (M : ℝ) (x₀ : E n) (R : ℝ),
      0 < R → closedBall x₀ R ⊆ unitBall n →
      (∀ x ∈ ball x₀ R, q j i x ≤ M) →
      ∀ y ∈ ball x₀ (R / 4),
        (∫ x, M - q j i x ∂dirichletBallProbability x₀ (R / 4)) ≤
          H * (M - q j i y + A * R ^ 2) := by
    intro j i M x₀ R hR hBall hM y hy
    have h := hHarnack j (v i) M x₀ R hR hBall hM y hy
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hAiA i) (sq_nonneg R))) hH'.le)
  obtain ⟨θ, C, hθ0, hθ1, hC, hStep⟩ :=
    exists_uniform_dirichlet_scalar_oscillation_step q hq hl hU.le hE₀ hH' hA hPair hAvg
  let Bv : Fin m → ℝ := fun i => E₁ * ‖v i‖ ^ 2
  have hBv (i : Fin m) : 0 ≤ Bv i := by dsimp [Bv]; positivity
  have hBound (j : ℕ) (i : Fin m) (x : E n) (hx : x ∈ unitBall n) : |q j i x| ≤ Bv i := by
    have h := ((realHessian (dst j) x (v i)).le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_right (((realHessian (dst j) x).le_opNorm (v i)).trans
        (mul_le_mul_of_nonneg_right (hHess j x (ball_subset_closedBall hx))
          (norm_nonneg _))) (norm_nonneg _))
    rw [Real.norm_eq_abs] at h
    exact h.trans_eq (by dsimp [q, Bv]; ring)
  obtain ⟨α, D₁, hα0, hα1, hD₁, hPower⟩ :=
    exists_uniform_dirichlet_scalar_oscillation_power q hq Bv hBv hBound hθ0 hθ1 hC hStep
  refine ⟨α, (2 * n : ℝ) ^ 2 * (3 / 2 * D₁), hα0, hα1, by positivity, ?_⟩
  intro j x₀ R hR hR1 hBall x hx y hy
  exact dirichlet_bilinear_holder_of_directional_oscillation_power
    (((f.output j).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous.continuousOn
    (fun z _ v w => realHessian_symm (f.output j).contDiffAt v w)
    v hBasis hPairs hα0.le hD₁ (hPower j) hR hR1 hBall hx hy

end PairFamily
end PDEWeak
