import PDEWeak.LLZPoisson

/-!
# Interior Poisson approximation after affine normalization

The affine coefficients may be arbitrarily large. We subtract them
together with the radial quadratic polynomial whose Laplacian equals
the central value of the source. Both are absorbed into the resulting
degree-two approximant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Metric Laplacian InnerProductSpace
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace PDEWeak.Initial
open Campanato

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M c K t : ℝ} {v : E → ℝ} {L : E →L[ℝ] ℝ} {H : Hess E}

private theorem add_polynomial (hs : ∀ a b, H a b = H b a)
    (h : Approx (v - poly c L H) 0 t K) : Approx v 0 t K := by
  obtain ⟨d,A,P,hP,h⟩ := h
  refine ⟨d+c,A+L,P+H,fun a b => by simp only [add_apply,hP a b,hs a b],?_⟩
  intro y hy
  have he : v y - poly (d+c) (A+L) (P+H) (y-0) =
      (v - poly c L H) y - poly d A P (y-0) := by
    simp only [Pi.sub_apply,poly,add_apply,sub_zero]
    ring
  rw [he]
  exact h y hy

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem radial_part {b : ℝ} (hb : |b| ≤ M)
    (c : ℝ) (L : E →L[ℝ] ℝ) :
    ∃ H : Hess E, (∀ a d, H a d = H d a) ∧ ContDiff ℝ 2 (poly c L H) ∧
      (∀ y, Δ (poly c L H) y = b) ∧ (∀ y : E, ‖y‖ ≤ 1 → |H y y| ≤ M) := by
  let N := Module.finrank ℝ E
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN
  let H : Hess E := (b/(N:ℝ)) • innerSL ℝ
  have he (x y : E) : H x y = b/N * ⟪x,y⟫ := rfl
  have hs (x y : E) : H x y = H y x := by
    rw [he, he, real_inner_comm]
  have hq (x : E) : H x x = b/N * ‖x‖^2 := by rw [he,real_inner_self_eq_norm_sq]
  refine ⟨H,hs,?_,?_,?_⟩
  · exact (contDiff_const.add L.contDiff).add
      (contDiff_const.mul (H.contDiff.clm_apply contDiff_id))
  · intro y
    have hh : fderiv ℝ (fderiv ℝ (poly c L H)) y = H := by
      simpa only [sub_zero] using poly_hessian 0 c L H hs y
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply,hh,Matrix.cons_val_zero,Matrix.cons_val_one,hq]
    simp [← show N = Module.finrank ℝ E from rfl]
    field_simp
  · intro y hy
    rw [hq,abs_mul,abs_div,abs_of_pos hN0,abs_of_nonneg (sq_nonneg ‖y‖)]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)).trans
      ((div_le_self (abs_nonneg _) hN).trans hb)

theorem poisson_with_affine (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (c : ℝ) (L : E →L[ℝ] ℝ) (M : ℝ), 0 ≤ M →
      ContDiff ℝ ∞ v →
      (∀ y ∈ closedBall (0:E) (1/16), |v y - (c + L y)| ≤ M) →
      (∀ y ∈ closedBall (0:E) (1/16), |Δ v y - Δ v 0| ≤ M * ‖y‖) →
      |Δ v 0| ≤ M → ∀ t : ℝ, 0 < t → t ≤ 1/64 → Approx v 0 t (C*M*t^(2+(1/2:ℝ))) := by
  obtain ⟨C,hC,h⟩ := poisson_approx_radius E (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  let R : ℝ := 1/16
  have hR : 0 < R := by norm_num [R]
  have hR' : R ≤ 1 := by norm_num [R]
  let A := 2/R^(2+(1/2:ℝ))
  have hA : 1 ≤ A := by
    apply (one_le_div (by positivity : 0 < R^(2+(1/2:ℝ)))).mpr
    exact (Real.rpow_le_one hR.le hR' (by norm_num)).trans (by norm_num)
  refine ⟨C*A,mul_pos hC (one_pos.trans_le hA),?_⟩
  intro v c L M hM hv hb hd h0 t ht htR
  obtain ⟨H,hs,hq,hΔ,hh⟩ := radial_part h0 c L
  have hw := (contDiff_infty.mp hv 2).sub hq
  apply add_polynomial (v := v) (c := c) (L := L) hs
  rw [mul_assoc C A M]
  refine h 0 R hR (v - poly c L H) (fun _ _ => hw.contDiffAt) hw.continuous.continuousOn
    (A*M) (mul_nonneg (zero_le_one.trans hA) hM) ?_ ?_ t ht (by norm_num [R]; exact htR)
  · intro y hy
    have hy' : ‖y‖ ≤ 1 := by
      rw [mem_closedBall,dist_zero_right] at hy
      exact hy.trans hR'
    rw [Pi.sub_apply,poly,sub_add_eq_sub_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
    have he : A*M*R^(2+(1/2:ℝ)) = 2*M := by
      unfold A
      field_simp
    rw [he]
    linarith [hb y hy, hh y hy']
  intro y hy
  have hy' : ‖y‖ ≤ 1 := by
    rw [mem_ball,dist_zero_right] at hy
    exact hy.le.trans hR'
  rw [(contDiff_infty.mp hv 2).contDiffAt.laplacian_sub hq.contDiffAt,hΔ,dist_zero_right]
  refine (hd y (ball_subset_closedBall hy)).trans (mul_le_mul
    (le_mul_of_one_le_left hM hA) ?_ (norm_nonneg _) (by positivity))
  exact (Real.rpow_one ‖y‖).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) hy' (by norm_num) (by norm_num))

end PDEWeak.Initial
