import PDEWeak.LLZPoisson

/-!
# Pointwise Poisson estimate in linear coordinates

The operator and its inverse have norm at most K. A ball of radius R/K
in the new coordinates stays within the original ball of radius R.
A quadratic approximation in the new coordinates therefore pulls back
to an ordinary concentric ball with constants uniform in the choice of
coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Laplacian Set
noncomputable section
namespace PDEWeak
open Campanato

section Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : E} {u : E → ℝ} {K B r : ℝ}

/-- Transport a quadratic approximation by the inverse linear map. -/
theorem Campanato.Approx.of_linear_chart (A : E ≃L[ℝ] E)
    (hK : 0 ≤ K) (hA : ‖A.symm.toContinuousLinearMap‖ ≤ K)
    (h : Approx (fun z => u (o + A z)) 0 (K*r) B) :
    Approx u o r B := by
  obtain ⟨c,L,H,hs,hb⟩ := h
  let T := A.symm.toContinuousLinearMap
  refine ⟨c, L.comp T, H.bilinearComp T T, fun a b => hs (T a) (T b), ?_⟩
  intro x hx
  have hmem : T (x-o) ∈ closedBall 0 (K*r) := by
    rw [mem_closedBall, dist_zero_right]
    apply (T.le_opNorm _).trans
    have hd : ‖x-o‖ ≤ r := by rw [← dist_eq_norm]; exact hx
    exact mul_le_mul hA hd (norm_nonneg _) hK
  have he : o + A (T (x-o)) = x := by
    change o + A (A.symm (x-o)) = x
    rw [A.apply_symm_apply, add_sub_cancel]
  have hh := hb _ hmem
  simp only [he, sub_zero] at hh
  exact hh

private theorem constant_bound (hb : ∀ y ∈ closedBall o r, |u y| ≤ B) :
    Approx u o r B :=
  ⟨0,0,0,by simp,fun y hy => by simpa [poly] using hb y hy⟩

end Pullback

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {β K : ℝ}

/-- An elliptic estimate for an operator transformed into Δ by a fixed
linear map. At large radii the supremum bound alone suffices. -/
theorem poisson_approx_ellipsoid (hβ : 0 < β) (hβ1 : β < 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (R : ℝ), 0 < R → ∀ (A : E ≃L[ℝ] E),
      ‖A.toContinuousLinearMap‖ ≤ K → ‖A.symm.toContinuousLinearMap‖ ≤ K →
      ∀ v : E → ℝ, (∀ y ∈ ball o R, ContDiffAt ℝ 2 v y) →
      ContinuousOn v (closedBall o R) →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall o R, |v y| ≤ M) →
      (∀ y, o + A y ∈ ball o R →
        |Δ (fun z => v (o + A z)) y| ≤ M/R^2 * (dist (o + A y) o / R) ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ R → Approx v o r (C*M*(r/R)^(2+β)) := by
  obtain ⟨C,hC,h⟩ := poisson_approx_scaled E hβ hβ1
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let D := max (C*(K^2)^(2+β)) ((4*K^2)^(2+β))
  refine ⟨D,by unfold D; positivity,?_⟩
  intro o R hR A hA hi v hv hu M hM hb hΔ r hr hrR
  have hs : 0 < R/K := div_pos hR hK0
  have hβ2 : 0 ≤ 2 + β := by positivity
  by_cases hsmall : K*r ≤ (R/K)/4
  · have hd (y : E) : dist (o + A y) o ≤ K * dist y 0 := by
      rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right]
      exact (A.toContinuousLinearMap.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hball : MapsTo (fun y => o + A y) (ball 0 (R/K)) (ball o R) := by
      intro y hy
      apply mem_ball.mpr
      exact (hd y).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK0).mp (mem_ball.mp hy))
    have hclosed : MapsTo (fun y => o + A y) (closedBall 0 (R/K)) (closedBall o R) := by
      intro y hy
      apply mem_closedBall.mpr
      exact (hd y).trans (by rw [mul_comm]; exact (le_div_iff₀ hK0).mp (mem_closedBall.mp hy))
    let w (y : E) := v (o + A y)
    have hw (y : E) (hy : y ∈ ball 0 (R/K)) : ContDiffAt ℝ 2 w y :=
      (hv _ (hball hy)).comp y (contDiffAt_const.add A.toContinuousLinearMap.contDiff.contDiffAt)
    have hbound (y : E) (hy : y ∈ ball 0 (R/K)) :
        |Δ w y| ≤ M/(R/K)^2 * (dist y 0 / (R/K))^β := by
      apply (hΔ y (hball hy)).trans
      have h' : R/K ≤ R := div_le_self hR.le hK
      have hdist : dist (o + A y) o / R ≤ dist y 0 / (R/K) := by
        rw [div_div_eq_mul_div, mul_comm (dist y 0)]
        exact div_le_div_of_nonneg_right (hd y) hR.le
      exact mul_le_mul (div_le_div_of_nonneg_left hM (by positivity)
        (pow_le_pow_left₀ hs.le h' 2))
        (Real.rpow_le_rpow (by positivity) hdist hβ.le) (by positivity) (by positivity)
    have hc : ContinuousOn w (closedBall 0 (R/K)) :=
      hu.comp (continuous_const.add A.continuous).continuousOn hclosed
    have hh := h 0 (R/K) hs w hw hc M hM (fun y hy => hb _ (hclosed hy))
      hbound (K*r) (by positivity) hsmall
    apply Campanato.Approx.of_linear_chart A hK0.le hi
    have hconst : C*M*(K*r/(R/K))^(2+β) ≤ D*M*(r/R)^(2+β) := by
      rw [show K*r/(R/K) = K^2*(r/R) by field_simp,
        Real.mul_rpow (sq_nonneg K) (by positivity)]
      calc
        _ = C*(K^2)^(2+β)*M*(r/R)^(2+β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) (by positivity)
    obtain ⟨c,L,H,hs',hh'⟩ := hh
    exact ⟨c,L,H,hs',fun y hy => (hh' y hy).trans hconst⟩
  · apply constant_bound
    intro y hy
    apply (hb y (closedBall_subset_closedBall hrR hy)).trans
    have hlarge : 1 ≤ (4*K^2)*(r/R) := by
      have haux := (div_lt_iff₀ (by positivity : (0:ℝ) < 4)).mp (not_le.mp hsmall)
      have hm := (div_lt_iff₀ hK0).mp haux
      rw [← mul_div_assoc, one_le_div hR]
      linarith only [hm]
    have hp := Real.one_le_rpow hlarge hβ2
    rw [Real.mul_rpow (by positivity) (by positivity)] at hp
    calc
      M ≤ M * ((4*K^2)^(2+β) * (r/R)^(2+β)) := le_mul_of_one_le_right hM hp
      _ = (4*K^2)^(2+β)*M*(r/R)^(2+β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (by positivity)


/-- Equivalent normalization with an unscaled source estimate. -/
theorem poisson_approx_ellipsoid_local (hβ : 0 < β) (hβ1 : β < 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (R : ℝ), 0 < R → ∀ (A : E ≃L[ℝ] E),
      ‖A.toContinuousLinearMap‖ ≤ K → ‖A.symm.toContinuousLinearMap‖ ≤ K →
      ∀ v : E → ℝ, (∀ y ∈ ball o R, ContDiffAt ℝ 2 v y) →
      ContinuousOn v (closedBall o R) →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall o R, |v y| ≤ M * R^(2+β)) →
      (∀ y, o + A y ∈ ball o R →
        |Δ (fun z => v (o + A z)) y| ≤ M * dist (o + A y) o ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ R → Approx v o r (C*M*r^(2+β)) := by
  obtain ⟨C,hC,h⟩ := poisson_approx_ellipsoid E hβ hβ1 hK
  refine ⟨C,hC,?_⟩
  intro o R hR A ha hi v hv hu M hM hb hd r hr hrR
  have he : C*M*r^(2+β) = C*(M*R^(2+β))*(r/R)^(2+β) := by
    rw [Real.div_rpow hr.le hR.le]
    field_simp
  rw [he]
  refine h o R hR A ha hi v hv hu _ (by positivity) hb ?_ r hr hrR
  intro y hy
  refine (hd y hy).trans_eq ?_
  rw [Real.div_rpow dist_nonneg hR.le, Real.rpow_add hR, Real.rpow_two]
  field_simp

end PDEWeak
