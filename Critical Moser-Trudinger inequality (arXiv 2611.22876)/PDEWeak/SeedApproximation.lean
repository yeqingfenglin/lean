import PDEWeak.SeedKernel
import PDEWeak.SeedError

/-!
# Quantitative smooth inputs for the Gibbs density

The input need not have zero trace. Its complex Hessian is semipositive
throughout the closed unit ball, and its first two real derivatives grow
at most polynomially as the approximation scale tends to zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff Topology NNReal Convolution
open KEBall KEBall.BedfordTaylor PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.Regularization.HolomorphicPullback

noncomputable section

namespace PDEWeak

open Seed
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn IsDecreasingApproximation)



/-- Smooth approximation with a linear bound on the squared integral error. -/
theorem seed_approximation {n : ℕ} {V : ComplexModel n → ℝ}
    (hv : Continuous V) (hp : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ r : E n → ℝ, ContDiff ℝ ∞ r ∧
        (∀ x ∈ closedUnitBall n, |r x| ≤ C) ∧
        (∀ x ∈ closedUnitBall n, ‖fderiv ℝ r x‖ ≤ C / δ) ∧
        (∀ x ∈ closedUnitBall n, ‖KEBall.realHessian r x‖ ≤ C / δ^2) ∧
        (∀ x ∈ closedUnitBall n, (KEBall.complexHessian r x).PosSemidef) ∧
        (∫ x in unitBall n, (r x - V (complexCoordinates n x))^2 ∂volume0 n) ≤ C * δ := by
  let B : Opens (ComplexModel n) := ⟨ball 0 2, isOpen_ball⟩
  let K := closedBall (0 : ComplexModel n) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let f := K.indicator V
  have hf : Integrable f volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact hv.continuousOn.integrableOn_compact hK
  have he : EqOn f V (ball 0 2) := by
    intro z hz
    exact indicator_of_mem (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3)) hz) _
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hfm (x : ComplexModel n) : ‖f x‖ ≤ M := by
    unfold f
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hM₀ x hx).trans (le_max_right _ _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact hM.le
  have hball (x : ComplexModel n) (hx : x ∈ B) : closedBall x 1 ⊆ K := by
    intro y hy
    apply mem_closedBall.mpr
    apply (dist_triangle y x 0).trans
    have h₁ : dist y x ≤ 1 := mem_closedBall.mp hy
    have h₂ : dist x 0 < 2 := mem_ball.mp hx
    linarith
  have hDec : IsDecreasingApproximation B V (regularize V) :=
    decreasing_explicitRegularization hp one_pos B.isOpen (Subset.rfl) (subset_univ _)
      hK (subset_univ _) hball
  have ho (j : ℕ) (x : ComplexModel n) (hx : x ∈ ball (0 : ComplexModel n) 2) :
      V x ≤ regularize V j x :=
    le_of_tendsto (hDec.2.2 x hx)
      ((eventually_ge_atTop j).mono fun _ hj => hDec.2.1 x hx hj)
  obtain ⟨A,hA,hd⟩ := derivative_bounds hv hM hfm
  obtain ⟨T,hT,ht⟩ := squared_error hv hf hM hfm he ho
  let C := M + 4 * A + T
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun δ hδ hδ' => ?_⟩
  let j := ⌊δ⁻¹⌋₊
  let q : ℝ := (j : ℝ) + 1
  have hq : 0 < q := by unfold q; positivity
  have hl : 1 / q ≤ δ := by
    have hh : δ⁻¹ < q := Nat.lt_floor_add_one _
    rw [div_le_iff₀ hq]
    have h := mul_le_mul_of_nonneg_left hh.le hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hu : q ≤ 2 / δ := by
    have hh : (j : ℝ) ≤ δ⁻¹ := Nat.floor_le (by positivity)
    have h := mul_le_mul_of_nonneg_right hh hδ.le
    rw [inv_mul_cancel₀ hδ.ne'] at h
    rw [le_div_iff₀ hδ]
    unfold q
    linarith
  let r := regularize V j ∘ complexCoordinates n
  have hpj : ContDiff ℝ ∞ (regularize V j) :=
    contDiff_translationPairing hf.locallyIntegrable
      (explicitRadialKernel_hasCompactSupport 1 one_pos j)
      (explicitRadialKernel_contDiff 1 one_pos j)
  have hr : ContDiff ℝ ∞ r := hpj.comp (complexCoordinates n).toContinuousLinearEquiv.contDiff
  refine ⟨r,hr,?_,?_,?_,?_,?_⟩
  · intro x _
    rw [← Real.norm_eq_abs]
    exact (pairing_bound hfm j (complexCoordinates n x)).trans (by unfold C; linarith)
  · intro x _
    refine (hd j x).1.trans ?_
    calc
      A * q ≤ A * (2 / δ) := mul_le_mul_of_nonneg_left hu hA.le
      _ = (2*A) / δ := by ring
      _ ≤ C / δ := div_le_div_of_nonneg_right (by unfold C; linarith) hδ.le
  · intro x _
    refine (hd j x).2.trans ?_
    calc
      A * q^2 ≤ A * (2 / δ)^2 := by gcongr
      _ = (4*A) / δ^2 := by ring
      _ ≤ C / δ^2 := div_le_div_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
  · intro x hx
    have hz : complexCoordinates n x ∈ B := by
      apply mem_ball_zero_iff.mpr
      rw [LinearIsometryEquiv.norm_map]
      exact (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
    rw [← complexHessian_coordinates (hr.contDiffAt (x := x))]
    have heq : r ∘ (complexCoordinates n).symm = regularize V j := by
      ext z
      simp only [r, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [heq]
    exact (hDec.1 j).2.2 _ hz
  · exact (ht j).trans (mul_le_mul (by unfold C; linarith) hl (by positivity) hC.le)

end PDEWeak

