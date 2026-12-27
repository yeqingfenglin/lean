import PDEWeak.DyadicGradient
import InteriorCMA.GreenCommute
import InteriorCMA.GreenTwice

/-!
# Gradient regularity from Green averaging errors

The double average F(t) = G(t) G(t) is C². Commutation expresses each
dyadic difference as averages of two small residuals. This estimates
the same two orders of derivatives used for the near and far terms in
Appendix A without introducing the singular Newton kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Metric Set InteriorCMA InteriorCMA.Regularity
open scoped Topology
noncomputable section
namespace PDEWeak.GreenGradient
open Campanato

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {o x : E} {a r R t₀ K t S : ℝ} {u : E → ℝ}

private theorem residual (hu : Continuous u) (ht : 0 < t) (hK : 0 ≤ K)
    (he : ∀ y ∈ closedBall x t, |green u t y - u y| ≤ K) :
    |u x - GG u t x| ≤ 2*K := by
  have hb (y : E) (hy : y ∈ closedBall x t) : |(G u t - u) y| ≤ K := by
    rw [Pi.sub_apply,G_real hu ht.le]
    exact he _ hy
  have h := G_bound_local ((continuous_G hu t).sub hu) ht hK hb
  rw [G_sub (continuous_G hu t) hu, Pi.sub_apply] at h
  rw [abs_sub_comm]
  exact (abs_sub_le _ (G u t x) _).trans
    ((add_le_add h (hb _ (mem_closedBall_self ht.le))).trans_eq (by ring))

private theorem GG_sub {v : E → ℝ} (hu : Continuous u) (hv : Continuous v) (t : ℝ) :
    GG (u-v) t = GG u t - GG v t := by
  unfold GG
  rw [G_sub hu hv,G_sub (continuous_G hu t) (continuous_G hv t)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem second_sub {v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E) :
    fderiv ℝ (fderiv ℝ (u-v)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  have he : fderiv ℝ (u-v) = fderiv ℝ u - fderiv ℝ v := funext fun y =>
    fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  rw [he]
  exact fderiv_sub ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private theorem increment (hu : Continuous u) (ht : 0 < t) (hK : 0 ≤ K)
    (he : ∀ s : ℝ, 0 < s → s ≤ t → ∀ y ∈ closedBall x (3*t),
      |green u s y - u y| ≤ K) :
    let N := 4*((Module.finrank ℝ E:ℝ)+1)
    ‖fderiv ℝ (GG u t) x - fderiv ℝ (GG u (t/2)) x‖ ≤ 6*N*K/t ∧
    ‖fderiv ℝ (fderiv ℝ (GG u t)) x - fderiv ℝ (fderiv ℝ (GG u (t/2))) x‖ * t
      ≤ 10*N^2*K/t := by
  intro N
  have hs := half_pos ht
  let v := u-GG u (t/2)
  let w := u-GG u t
  have hv := hu.sub (GG_two hu hs).continuous
  have hw := hu.sub (GG_two hu ht).continuous
  have hb (b s : ℝ) (_hb : 0 < b) (hs : 0 < s) (hb' : b ≤ t) (hs' : s ≤ t)
      (y : E) (hy : y ∈ closedBall x (2*b)) : |(u-GG u s) y| ≤ 2*K := by
    apply residual hu hs hK
    intro z hz
    exact he s hs hs' z (mem_closedBall.mpr (by
      linarith [dist_triangle z y x,mem_closedBall.mp hy,mem_closedBall.mp hz]))
  obtain ⟨_,hv1,hv2⟩ := GG_bounds hv ht (by positivity : 0 ≤ 2*K)
    (hb t (t/2) ht hs le_rfl (half_le_self ht.le))
  obtain ⟨_,hw1,hw2⟩ := GG_bounds hw hs (by positivity : 0 ≤ 2*K)
    (hb (t/2) t hs ht (half_le_self ht.le) le_rfl)
  have h : GG u t - GG u (t/2) = GG v t - GG w (t/2) := by
    unfold v w
    rw [GG_sub hu (GG_two hu hs).continuous, GG_sub hu (GG_two hu ht).continuous,
      show GG (GG u (t/2)) t = GG (GG u t) (t/2) from GG_commute hu ht hs]
    abel
  constructor
  · rw [← fderiv_sub ((GG_two hu ht).differentiable (by norm_num) x)
      ((GG_two hu hs).differentiable (by norm_num) x),h,
      fderiv_sub ((GG_two hv ht).differentiable (by norm_num) x)
        ((GG_two hw hs).differentiable (by norm_num) x)]
    exact (norm_sub_le _ _).trans ((add_le_add hv1 hw1).trans_eq (by unfold N; ring))
  · rw [← second_sub (GG_two hu ht) (GG_two hu hs),h,second_sub (GG_two hv ht) (GG_two hw hs)]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le
      (fderiv ℝ (fderiv ℝ (GG v t)) x) (fderiv ℝ (fderiv ℝ (GG w (t/2))) x)) ht.le) ?_
    refine (mul_le_mul_of_nonneg_right (add_le_add hv2 hw2) ht.le).trans_eq ?_
    unfold N
    field_simp
    ring

/-- Interior gradient estimate, uniform in the centre. The error may have either sign. -/
theorem green_gradient_uniform (ha : 0 < a) (ha1 : a < 1) (_hr : 0 < r)
    (hrR : r < R) (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (u : E → ℝ) (M K : ℝ), 0 ≤ M → 0 ≤ K → Continuous u →
      (∀ x ∈ ball o R, |u x| ≤ M) →
      (∀ x ∈ ball o R, ∀ t : ℝ, 0 < t → t < t₀ → |green u t x - u x| ≤ K*t^(1+a)) →
      GradientBound u (ball o r) a (C*(M+K)) ∧ ∀ x ∈ ball o r, ‖fderiv ℝ u x‖ ≤ C*(M+K) := by
  let S := min (t₀/2) ((R-r)/4)
  have hS : 0 < S := lt_min (by linarith) (by linarith)
  have htS : S < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀)
  have hRS : 3*S+r < R := by linarith [show S ≤ (R-r)/4 from min_le_right _ _]
  let N := 4*((Module.finrank ℝ E:ℝ)+1)
  have hN : 0 < N := by unfold N; positivity
  let A := N/S/S^a + ((N/S)^2*S)/S^a + 6*N + 10*N^2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,h⟩ := sum_scales (E := E) ha ha1 hS
  refine ⟨C*A,by positivity,?_⟩
  intro o u M K hM hK hu hm he
  rw [mul_assoc]
  have hball (x : E) (hx : x ∈ ball o r) : closedBall x (3*S) ⊆ ball o R := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle y x o,mem_ball.mp hx,mem_closedBall.mp hy])
  have hM' : M ≤ M+K := le_add_of_nonneg_right hK
  have hK' : K ≤ M+K := le_add_of_nonneg_left hM
  apply h _ (by positivity) o r u (fun j => GG u (scale S j))
    (fun j => GG_two hu (scale_pos hS j))
  · intro x hx
    have hs : Tendsto (scale S) atTop (𝓝 0) := by
      unfold scale
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul S
    have ht : Tendsto (fun j => 2*(K*scale S j ^ (1+a))) atTop (𝓝 0) := by
      have hpos : 0 < 1+a := by positivity
      simpa [Real.zero_rpow hpos.ne'] using
        ((hs.rpow_const (Or.inr hpos.le)).const_mul K).const_mul 2
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
    rw [dist_comm,Real.dist_eq]
    apply lt_of_le_of_lt _ hj
    have hp := scale_pos hS j
    have hl := scale_le hS j
    exact residual hu hp (by positivity) (fun y hy =>
      he y (hball x hx (closedBall_subset_closedBall (by linarith : scale S j ≤ 3*S) hy))
        _ hp (hl.trans_lt htS))
  · intro x hx
    rw [show scale S 0 = S by simp [scale]]
    obtain ⟨_,h1,h2⟩ := GG_bounds (x := x) hu hS hM (fun y hy =>
      hm y (hball x hx (closedBall_subset_closedBall (by linarith : 2*S ≤ 3*S) hy)))
    have h1' : N/S/S^a ≤ A := by
      unfold A
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
    have h2' : ((N/S)^2*S)/S^a ≤ A := by
      unfold A
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)
    constructor
    · refine h1.trans ?_
      calc
        _ = N/S/S^a * M * S^a := by unfold N; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1' hM' hM hA.le) (by positivity)
    · refine (mul_le_mul_of_nonneg_right h2 hS.le).trans ?_
      calc
        _ = ((N/S)^2*S)/S^a * M * S^a := by unfold N; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h2' hM' hM hA.le) (by positivity)
  · intro j x hx
    rw [scale_succ]
    have hp := scale_pos hS j
    have hl := scale_le hS j
    have he' (s : ℝ) (hs : 0 < s) (hs' : s ≤ scale S j)
        (y : E) (hy : y ∈ closedBall x (3*scale S j)) :
        |green u s y - u y| ≤ K*scale S j ^ (1+a) := by
      apply (he y (hball x hx (closedBall_subset_closedBall
        (by linarith : 3*scale S j ≤ 3*S) hy)) _ hs ((hs'.trans hl).trans_lt htS)).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hs' (by positivity)) hK
    obtain ⟨h1,h2⟩ := increment hu hp (by positivity) he'
    have h1' : 6*N ≤ A := le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (by positivity)) (by positivity)
    have h2' : 10*N^2 ≤ A := le_add_of_nonneg_left (by positivity)
    constructor
    · refine h1.trans ?_
      calc
        _ = 6*N*K*scale S j ^ a := by
          rw [Real.rpow_add hp,Real.rpow_one]; unfold N; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1' hK' hK hA.le) (by positivity)
    · refine h2.trans ?_
      calc
        _ = 10*N^2*K*scale S j ^ a := by
          rw [Real.rpow_add hp,Real.rpow_one]; unfold N; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h2' hK' hK hA.le) (by positivity)

theorem green_gradient (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hrR : r < R) (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (M K : ℝ), 0 ≤ M → 0 ≤ K → Continuous u →
      (∀ x ∈ ball o R, |u x| ≤ M) →
      (∀ x ∈ ball o R, ∀ t : ℝ, 0 < t → t < t₀ → |green u t x - u x| ≤ K*t^(1+a)) →
      GradientBound u (ball o r) a (C*(M+K)) ∧ ∀ x ∈ ball o r, ‖fderiv ℝ u x‖ ≤ C*(M+K) := by
  obtain ⟨C,hC,h⟩ := green_gradient_uniform (E := E) ha ha1 hr hrR ht₀
  exact ⟨C,hC,h o⟩

end PDEWeak.GreenGradient
