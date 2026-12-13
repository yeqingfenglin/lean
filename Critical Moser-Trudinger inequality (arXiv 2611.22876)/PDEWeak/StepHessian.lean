import PDEWeak.StepData
import KEBall.MoserTrudingerGibbsHessianUniform

/-!
# A quantitative one-step real Hessian estimate

The lower ellipticity constant of the cofactor operator decays at most
like the reciprocal of one plus the squared input gradient. Testing the
second directional derivative plus the square of the first derivative
then gives an arbitrarily small coefficient on the input Hessian, while
retaining quadratic dependence on the gradient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace Metric Set
open scoped ComplexOrder ContDiff
open KEBall KEBall.MoserTrudinger

namespace PDEWeak

variable {n : ℕ} {γ B δ : ℝ} {q v : E n → ℝ}

private theorem step_threshold {c T D : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hD : 0 < D) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ D + 1 ≤ C ∧ ∀ G H z : ℝ, 0 ≤ H →
      C*(1+G^2) + δ*H < z + G^2 →
      0 < 2 * (c / (1+G^2)) * z^2 - T * (H + 2*G^2) := by
  let k := (2*T + T/δ) / c
  have hk : 0 < k := by unfold k; positivity
  have hkc : c*k = 2*T + T/δ := mul_div_cancel₀ _ hc.ne'
  refine ⟨D + k + 2, by positivity, by linarith, ?_⟩
  intro G H z hH hz
  have hP : 0 < 1 + G^2 := by positivity
  have hD' := mul_pos hD hP
  have hk' := mul_pos hk hP
  have hδ' := mul_nonneg hδ.le hH
  have hz₁ : k*(1+G^2) < z := by linarith only [hz,hD',hδ',sq_nonneg G]
  have hz₂ : G^2 + δ*H < z := by linarith only [hz,hD',hk']
  have hz₀ := hk'.trans hz₁
  have hcoeff : T ≤ c*k*δ := by
    rw [hkc, add_mul, div_mul_cancel₀ _ hδ.ne']
    exact le_add_of_nonneg_left (by positivity)
  have hcoeff' : 2*T ≤ c*k := hkc.symm ▸ le_add_of_nonneg_right (by positivity)
  have hck : c*k < c/(1+G^2)*z := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hP, mul_assoc]
    exact mul_lt_mul_of_pos_left hz₁ hc
  apply sub_pos.mpr
  calc
    _ ≤ c*k*(G^2 + δ*H) := by
      linarith only [mul_le_mul_of_nonneg_right hcoeff hH,
        mul_le_mul_of_nonneg_right hcoeff' (sq_nonneg G)]
    _ < c*k*z := mul_lt_mul_of_pos_left hz₂ (mul_pos hc hk)
    _ ≤ (c/(1+G^2)*z)*z := mul_le_mul_of_nonneg_right hck.le hz₀.le
    _ ≤ _ := by linarith only [show 0 ≤ c/(1+G^2)*z^2 by positivity]

/-- Only the lower cofactor bound is needed. Its reciprocal has quadratic
growth in the gradient in every dimension. -/
private theorem step_ellipticity (hn : 0 < n) (hγ : 0 < γ) (B : ℝ) :
    ∃ c F D : ℝ, 0 < c ∧ 0 < F ∧ 0 < D ∧ ∀ q v : E n → ℝ, GibbsStep γ B q v →
      ∀ G : ℝ, 0 ≤ G → (∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G) →
      (∀ x ∈ unitBall n, gibbsDensity γ q x ≤ F) ∧
      (∀ x ∈ unitBall n, ∀ z : E n,
        c / (1+G^2) * ‖z‖^2 ≤ inner ℝ (dirichletCofactorOperator v x z) z) ∧
      (∀ x ∈ unitSphere n, ∀ z : E n, ‖z‖ = 1 →
        |realHessian v x z z| ≤ D*(1+G^2)) := by
  obtain ⟨a,b,ha,hb,hd⟩ := gibbs_step_density hn hγ B
  obtain ⟨T,hT,ht⟩ := exists_uniform_trace_bound_of_gibbs_density (B := B) hn hγ.le ha hb
  obtain ⟨D,hD,hbdy⟩ := exists_uniform_boundary_hessian_bound_of_gibbs_density hn hγ.le ha hb
  refine ⟨a^n * (T⁻¹ / 4),b^n,D,by positivity,by positivity,hD,?_⟩
  intro q v h G hG hg
  have hden (x : E n) (hx : x ∈ unitBall n) := hd q v h x (ball_subset_closedBall hx)
  have hgrad (x : E n) (hx : x ∈ unitBall n) := hg x (ball_subset_closedBall hx)
  have htr := ht v q h.hv h.hq h.hv0 h.hq0 h.hvP h.hqP h.hEq hden
    (fun z hz => (h.hqB z hz).1) G hG hgrad
  have hf : SmoothNear (closedUnitBall n) (gibbsDensity γ q) :=
    ⟨univ,isOpen_univ,subset_univ _,(((contDiff_const.mul h.hq).exp).div_const _).contDiffOn⟩
  refine ⟨fun x hx => (hden x hx).2,?_,
    hbdy v q h.near h.hq h.hv0 h.hvP h.hEq hden G hG hgrad⟩
  intro x hx z
  have he : a^n * (T⁻¹ / 4) / (1+G^2) = a^n * ((T*(1+G^2))⁻¹ / 4) := by
    rw [mul_inv]
    ring
  rw [he]
  exact (dirichletCofactorOperator_bounds_of_det_trace h.near hf h.hvP h.hEq ha hb
    (show 0 < T*(1+G^2) by positivity) (hd q v h) htr (ball_subset_closedBall hx)).2 z

private theorem step_directional_bound (hn : 0 < n) (hγ : 0 < γ) (h : GibbsStep γ B q v)
    {G H c F R : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hc : 0 < c) (hF : 0 < F)
    (hgq : ∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G)
    (hgv : ∀ x ∈ closedUnitBall n, ‖fderiv ℝ v x‖ ≤ G)
    (hhq : ∀ x ∈ closedUnitBall n, ‖realHessian q x‖ ≤ H)
    (hd : ∀ x ∈ unitBall n, gibbsDensity γ q x ≤ F)
    (hell : ∀ x ∈ unitBall n, ∀ z : E n,
      c * ‖z‖^2 ≤ inner ℝ (dirichletCofactorOperator v x z) z)
    (hbound : ∀ x ∈ unitSphere n, ∀ z : E n, ‖z‖ = 1 → |realHessian v x z z| + G^2 ≤ R)
    (hpos : ∀ s : ℝ, R < s + G^2 → 0 < 2*c*s^2 - γ*F*(H + 2*G^2)) :
    ∀ x ∈ closedUnitBall n, ∀ z : E n, ‖z‖ = 1 → realHessian v x z z ≤ R := by
  have hA (x : E n) (hx : x ∈ unitBall n) : (dirichletCofactorOperator v x).IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff _).mpr
    refine ⟨?_, fun z => (mul_nonneg hc.le (sq_nonneg _)).trans (hell x hx z)⟩
    intro r s
    rw [← dirichletCofactorOfMatrix_complexHessian]
    exact (dirichletCofactorOfMatrix_symmetric (h.hvP x hx).isHermitian r s).trans
      (real_inner_comm _ _)
  have hprev (x : E n) (hx : x ∈ unitBall n) (z : E n) (hz : ‖z‖ = 1) :
      realHessian q x z z ≤ H := by
    have hq := ((realHessian q x z).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((realHessian q x).le_opNorm z) (norm_nonneg z))
    rw [hz,mul_one,mul_one,Real.norm_eq_abs] at hq
    exact (le_abs_self _).trans (hq.trans (hhq x (ball_subset_closedBall hx)))
  intro x hx z hz
  let W : E n → ℝ := fun y => realHessian v y z z + (fderiv ℝ v y z)^2
  have hfirst := h.hv.fderiv_right (m := ∞) (by simp)
  have hsecond := hfirst.fderiv_right (m := ∞) (by simp)
  have hW : SmoothNear (closedUnitBall n) W :=
    ⟨univ,isOpen_univ,subset_univ _,
      (((hsecond.clm_apply contDiff_const).clm_apply contDiff_const).add
        ((hfirst.clm_apply contDiff_const).pow 2)).contDiffOn⟩
  have hp (y : E n) (hy : y ∈ closedUnitBall n) : (fderiv ℝ v y z)^2 ≤ G^2 := by
    have hle := (fderiv ℝ v y).le_opNorm z
    rw [hz, mul_one, Real.norm_eq_abs] at hle
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle.trans (hgv y hy)) 2
  apply (show realHessian v x z z ≤ W x from le_add_of_nonneg_right (sq_nonneg _)).trans
  apply dirichlet_le_boundary_of_contraction_positive_above
    (EuclideanSpace.basisFun (Fin (2*n)) ℝ) hA hW _ _ x hx
  · intro y hy
    exact (add_le_add (le_abs_self _) (hp y (sphere_subset_closedBall hy))).trans
      (hbound y hy z hz)
  · intro y hy hlarge
    have ht := hpos (realHessian v y z z)
      (hlarge.trans_le (add_le_add le_rfl (hp y (ball_subset_closedBall hy))))
    exact ht.trans_le (gibbs_directional_hessian_square_source hn hγ.le hF.le hG hc.le hH
      h.hv h.hq h.hvP h.hEq hd hell (fun r hr => hgv r (ball_subset_closedBall hr))
      (fun r hr => hgq r (ball_subset_closedBall hr)) hprev hz hy)

/-- The coefficient on the input Hessian can be chosen arbitrarily small.
The other constant is independent of both derivative bounds. -/
theorem gibbs_step_hessian (hn : 0 < n) (hγ : 0 < γ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q v : E n → ℝ, GibbsStep γ B q v →
      ∀ G H : ℝ, 0 ≤ G → 0 ≤ H →
        (∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G) →
        (∀ x ∈ closedUnitBall n, ‖fderiv ℝ v x‖ ≤ G) →
        (∀ x ∈ closedUnitBall n, ‖realHessian q x‖ ≤ H) →
        ∀ x ∈ closedUnitBall n, ‖realHessian v x‖ ≤ C*(1+G^2) + δ*H := by
  obtain ⟨c,F,D,hc,hF,hD,hdata⟩ := step_ellipticity hn hγ B
  obtain ⟨C,hC,hDC,hth⟩ := step_threshold hc (mul_pos hγ hF) (add_pos hD hB) hδ
  refine ⟨C,hC,?_⟩
  intro q v h G H hG hH hgq hgv hhq
  obtain ⟨hd,hell,hs⟩ := hdata q v h G hG hgq
  have hbound (x : E n) (hx : x ∈ unitSphere n) (z : E n) (hz : ‖z‖ = 1) :
      |realHessian v x z z| + G^2 ≤ C*(1+G^2) + δ*H := by
    have hdc := mul_le_mul_of_nonneg_right (show D+1 ≤ C by linarith only [hDC,hB])
      (show 0 ≤ 1+G^2 by positivity)
    linarith only [hs x hx z hz,hdc,mul_nonneg hδ.le hH]
  have hupper := step_directional_bound hn hγ h hG hH
    (show 0 < c/(1+G^2) by positivity) hF hgq hgv hhq hd hell hbound
    (fun s => hth G H s hH)
  intro x hx
  apply norm_realHessian_le_of_unit_test h.hv.contDiffAt (by positivity)
  intro z hz
  rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hx₁ | hx₁
  · have hpos : 0 < realMetricForm v x z z := by
      rw [realMetricForm_eq]
      exact hermitianRealification_pos (h.hvP x (mem_ball_zero_iff.mpr hx₁)) z
        (by intro he; simp [he] at hz)
    rw [realMetricForm_eq_average_hessian h.hv.contDiffAt] at hpos
    have hJ := hupper x hx (J z) (by rw [norm_J,hz])
    exact abs_le.mpr ⟨by linarith only [hpos,hJ],hupper x hx z hz⟩
  · exact (le_add_of_nonneg_right (sq_nonneg G)).trans
      (hbound x (mem_sphere_zero_iff_norm.mpr hx₁) z hz)

end PDEWeak
