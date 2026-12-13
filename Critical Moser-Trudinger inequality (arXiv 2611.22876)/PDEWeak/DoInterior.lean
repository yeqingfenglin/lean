import PDEWeak.DoLogContact
import PDEWeak.DoHessianContact
import PDEWeak.DoPenalty
import PDEWeak.DoWeighted

/-!
# Interior spatial gradient estimate by a two-point maximum

For K = M² + 2 the weight K - |x|² - U(t,x)² is at least one.
At a positive maximum, simultaneous translation of x and y gives a
matrix inequality. Moving x alone controls the distance penalty by a
directional derivative, whose square is estimated using the positive
term in the complex Hessian of U². The backward time test controls
the log determinant difference, with no mixed derivative of the
parabolic equation needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff NNReal Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian IsLocallyBoundedPshOn)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {U : ℝ → ComplexModel n → ℝ} {b a M m A L t D : ℝ}
  {x y : ComplexModel n}

/-- Every positive interior maximizing pair forces an upper bound for L
depending only on n and the previously established estimates. -/
theorem do_interior_contact (hn : 0 < n) (hf : DoFlow b U) (h : DoControl U a M m A)
    (hb : 0 < b) (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hA : 0 < A) (hL : 0 ≤ L)
    (ht : t ∈ Ioc a (1/2:ℝ)) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1)
    (hxy : U t x < U t y)
    (hmax : ∀ s ∈ Icc a (1/2:ℝ), ∀ z ∈ closedBall (0 : ComplexModel n) 1,
      ∀ w ∈ closedBall (0 : ComplexModel n) 1, doPenalty U a M L s z w ≤ doPenalty U a M L t x y) :
    L ≤ doGradientConstant n M (M^2+2) A := by
  have ht' : t ∈ Icc a (1/2:ℝ) := ⟨ht.1.le,ht.2⟩
  have ht₀ : t ∈ Ioc 0 (1/2:ℝ) := ⟨ha.trans ht.1,ht.2⟩
  have hu (z : ComplexModel n) (hz : z ∈ ball 0 1) : ContDiffAt ℝ 2 (U t) z :=
    ((hf.smooth t ht₀).contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  let D := (U t y-U t x)/(M^2+2-‖x‖^2-(U t x)^2)
  have hk := h.weight ht' (ball_subset_closedBall hx)
  have hk' := zero_lt_one.trans_le hk
  have hD : 0 < D := div_pos (sub_pos.mpr hxy) hk'
  have he : U t y-U t x = D*(M^2+2-‖x‖^2-(U t x)^2) :=
    (div_mul_cancel₀ _ hk'.ne').symm
  have hux := h.amplitude t ht' x (ball_subset_closedBall hx)
  have hD' : D ≤ 2*M := by
    refine (le_mul_of_one_le_right hD.le hk).trans ?_
    rw [← he]
    linarith [(abs_le.mp hux).1,(abs_le.mp (h.amplitude t ht' y (ball_subset_closedBall hy))).2]
  obtain ⟨hs,htime,hboth⟩ := do_penalty_contact h ht hx hy he hmax
  have hspace := do_space_contact (hu x hx) he hs
  have hlog := do_log_contact hf h hb ha hM ht hx hy hD he htime
  obtain ⟨B,hB,hdir,hess⟩ := do_hessian_contact (hu x hx) (hu y hy) he hboth
  have htrace := do_matrix_bound hn (hf.equation t ht₀ x hx).1
    (hf.equation t ht₀ y hy).1 hB hD hess hlog
  have hp : 0 ≤ -(2*U t x) := neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h.nonpos hm ht' (ball_subset_closedBall hx)))
  have htau := sub_pos.mpr ht.1
  have hr : 0 ≤ 2*M^2+(n:ℝ)*(M^2+2)/(t-a) := by positivity
  have hJ := htrace.trans (mul_le_mul_of_nonneg_right (h.determinant t ht' x hx).2.le
    (pow_nonneg (add_nonneg (mul_nonneg hp (Nat.cast_nonneg n)) hr) n))
  have hi : |inner ℝ x (y-x)| ≤ ‖y-x‖ :=
    (abs_real_inner_le_norm x (y-x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hx).le)
  have hr0 : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro hyx
    exact hxy.ne (congrArg (U t) hyx.symm)))
  exact do_weighted_bound htau (by linarith [ht.2]) hM (by positivity) hA hp
    (by linarith [(abs_le.mp hux).1]) hr le_rfl hJ (hdir (y-x)) hux hD hD' hi hk hr0 hL hspace

end PDEWeak
