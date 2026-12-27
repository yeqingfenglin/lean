import PDEWeak.DyadicScale

/-!
# Summing the gradient contributions on small and large scales

At scale t the gradient increment is bounded by A t^a and its derivative
by A t^(a-1). Small scales give a convergent series. For large scales
we use the mean value theorem. Only the approximants need be smooth.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Metric Set
open scoped Topology
noncomputable section
namespace PDEWeak.GreenGradient
open Campanato InteriorCMA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : E} {S r a : ℝ}

theorem sum_scales (ha : 0 < a) (ha1 : a < 1) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (o : E) (r : ℝ) (u : E → ℝ) (v : ℕ → E → ℝ),
      (∀ j, ContDiff ℝ 2 (v j)) →
      (∀ x ∈ ball o r, Tendsto (fun j => v j x) atTop (𝓝 (u x))) →
      (∀ x ∈ ball o r, ‖fderiv ℝ (v 0) x‖ ≤ A * S^a ∧
        ‖fderiv ℝ (fderiv ℝ (v 0)) x‖ * S ≤ A * S^a) →
      (∀ j, ∀ x ∈ ball o r,
        ‖fderiv ℝ (v j) x - fderiv ℝ (v (j+1)) x‖ ≤ A * scale S j ^ a ∧
        ‖fderiv ℝ (fderiv ℝ (v j)) x - fderiv ℝ (fderiv ℝ (v (j+1))) x‖ *
          scale S j ≤ A * scale S j ^ a) →
      GradientBound u (ball o r) a (C*A) ∧ ∀ x ∈ ball o r, ‖fderiv ℝ u x‖ ≤ C*A := by
  let q := (1/2:ℝ)^a
  have hq : 1/2 < q := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) ha1
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let B := 1 / (2*q-1)
  let T := 1 / (1-q)
  have hB : 1 ≤ B := (one_le_div (by linarith : 0 < 2*q-1)).mpr (by linarith)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hT : 0 < T := div_pos one_pos (by linarith)
  let C := (1+T)*S^a + 2*(1+T) + (T+B+T)*2^a
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro A hA o r u v hv hlim hbase hstep
  let D j := fderiv ℝ (v j)
  let H j := fderiv ℝ (D j)
  have hD (j : ℕ) := (hv j).differentiable (by norm_num)
  have hH (j : ℕ) := ((hv j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hscale : Tendsto (scale S) atTop (𝓝 0) := by
    unfold scale
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul S
  have htail : Tendsto (fun j => T*A*scale S j ^ a) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using (hscale.rpow_const (Or.inr ha.le)).const_mul (T*A)
  have hl (x : E) : ∃ L : E →L[ℝ] ℝ, x ∈ ball o r →
      ∀ j, ‖D j x-L‖ ≤ T*A*scale S j ^ a := by
    by_cases hx : x ∈ ball o r
    · obtain ⟨L,_,h⟩ := scale_limit (f := fun j => D j x) ha hS (fun j => (hstep j x hx).1)
      exact ⟨L,fun _ j => by simpa only [T, q, tailFactor, one_div, inv_mul_eq_div] using h j⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose L hL using hl
  have hu : TendstoUniformlyOn D L atTop (ball o r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [htail.eventually (gt_mem_nhds hε)] with j hj
    intro x hx
    rw [dist_comm,dist_eq_norm]
    exact (hL _ hx j).trans_lt hj
  have hd (x : E) (hx : x ∈ ball o r) : HasFDerivAt u (L x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hu
      (fun j z _ => (hD j z).hasFDerivAt) hlim hx
  have hsup (x : E) (hx : x ∈ ball o r) : ‖fderiv ℝ u x‖ ≤ (1+T)*A*S^a := by
    rw [(hd x hx).fderiv]
    have h := hL x hx 0
    rw [show scale S 0 = S by simp [scale], norm_sub_rev] at h
    exact (norm_le_norm_sub_add (L x) (D 0 x)).trans
      ((add_le_add h (hbase x hx).1).trans_eq (by ring))
  have hcoarse (j : ℕ) (x : E) (hx : x ∈ ball o r) :
      ‖H j x‖ * scale S j ≤ B*A*scale S j ^ a := by
    induction j with
    | zero =>
      rw [show scale S 0 = S by simp [scale]]
      exact (hbase x hx).2.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hA hB) (by positivity))
    | succ j ih =>
      have hdiff := (hstep j x hx).2
      rw [← dist_eq_norm (H j x) (H (j+1) x),dist_comm,dist_eq_norm] at hdiff
      have hs := scale_pos hS j
      have hn := mul_le_mul_of_nonneg_right
        (norm_le_norm_sub_add (H (j+1) x) (H j x)) hs.le
      rw [add_mul] at hn
      have hh := hn.trans (add_le_add hdiff ih)
      have he : 2*q*B = 1+B := by unfold B; field_simp [show 2*q-1 ≠ 0 by linarith]; ring
      rw [scale_succ, div_eq_mul_one_div, Real.mul_rpow hs.le (by norm_num)]
      change _ ≤ B*A*(scale S j ^ a * q)
      linarith only [hh,congrArg (fun z => z*A*scale S j ^ a) he]
  refine ⟨⟨fun x hx => (hd x hx).differentiableAt,?_⟩,?_⟩
  · intro x hx y hy
    have hCA := mul_nonneg hC.le hA
    by_cases hxy : y = x
    · subst y
      rw [sub_self,norm_zero]
      positivity
    have hd0 := dist_pos.mpr hxy
    rcases le_total S (dist y x) with hfar | hnear
    · have hc : 2*(1+T) ≤ C := by
        unfold C
        linarith [show 0 ≤ (1+T)*S^a by positivity,show 0 ≤ (T+B+T)*2^a by positivity]
      calc
        _ ≤ ‖fderiv ℝ u y‖ + ‖fderiv ℝ u x‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (hsup y hy) (hsup x hx)
        _ = 2*(1+T)*A*S^a := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc hA)
          (Real.rpow_le_rpow hS.le hfar ha.le) (by positivity) hCA
    obtain ⟨j,hj,hj'⟩ := scale_cover hd0 hnear
    have hs := scale_pos hS j
    have hmid : ‖D j y-D j x‖ ≤ B*A*scale S j ^ a := by
      have hb (z : E) (hz : z ∈ ball o r) : ‖fderiv ℝ (D j) z‖ ≤ B*A*scale S j ^ a / scale S j :=
        (le_div_iff₀ hs).mpr (hcoarse j z hz)
      have h := (convex_ball o r).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := D j) (fun z _ => hH j z) hb hx hy
      rw [← dist_eq_norm y x] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hj (by positivity :
        0 ≤ B*A*scale S j ^ a / scale S j)).trans_eq (div_mul_cancel₀ _ hs.ne'))
    rw [(hd x hx).fderiv, (hd y hy).fderiv, ← dist_eq_norm]
    have hc : (T+B+T)*2^a ≤ C := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ dist (L y) (D j y) + dist (D j y) (D j x) + dist (D j x) (L x) :=
        dist_triangle4 _ _ _ _
      _ ≤ T*A*scale S j ^ a + B*A*scale S j ^ a + T*A*scale S j ^ a := by
        rw [dist_comm (L y)]
        simp only [dist_eq_norm]
        exact add_le_add (add_le_add (hL _ hy j) hmid) (hL _ hx j)
      _ = (T+B+T)*A*scale S j ^ a := by ring
      _ ≤ (T+B+T)*A*(2*dist y x)^a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hj' ha.le) (by positivity)
      _ = (T+B+T)*2^a*A*dist y x^a := by rw [Real.mul_rpow (by norm_num) dist_nonneg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA) (by positivity)
  · intro x hx
    have hc : (1+T)*S^a ≤ C := by
      unfold C
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (hsup x hx).trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc hA)

end PDEWeak.GreenGradient
