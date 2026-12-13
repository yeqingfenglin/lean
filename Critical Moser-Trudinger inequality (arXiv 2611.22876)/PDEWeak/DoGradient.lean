import PDEWeak.DoInterior
import PDEWeak.DoMaximum

/-!
# Uniform spatial Lipschitz estimates up to the sphere

The first and second order contact tests bound the coefficient of
the distance penalty at any positive maximum. A larger coefficient
therefore bounds all spatial differences, uniformly over each tail.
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

theorem DoFlow.weighted_difference (hf : DoFlow b U) (hn : 0 < n) (hb : 0 < b)
    (h : DoControl U a M m A) (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hA : 0 < A)
    (hl : 2*A ≤ L) (hl' : doGradientConstant n M (M^2+2) A < L)
    (ht : t ∈ Icc a (1/2:ℝ)) (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    (t-a)^n * (U t y-U t x) ≤ L * (M^2+2) * ‖y-x‖ := by
  have hL : 0 ≤ L := le_trans (by positivity) hl
  have hpen : doPenalty U a M L t x y ≤ 0 := by
    by_contra! hp
    obtain ⟨r,z,w,hr,hz,hw,hzw,hmax⟩ := do_positive_max hn hf h ha hm hA hl ht hx hy hp
    exact hl'.not_ge (do_interior_contact hn hf h hb ha hM hm hA hL hr hz hw hzw hmax)
  have hk := zero_lt_one.trans_le (h.weight ht hx)
  refine ((div_le_iff₀ hk).mp (sub_nonpos.mp hpen)).trans ?_
  rw [mul_right_comm L (M^2+2)]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))) (by positivity)

/-- Only the coarse delayed bounds enter the constant. -/
theorem do_spatial_lipschitz (hn : 0 < n) (hb : 0 < b)
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hA : 0 < A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℝ≥0, ∀ W : ℝ → ComplexModel n → ℝ, DoFlow b W → DoControl W a M m A →
      ∀ s ∈ Icc (a+δ) (1/2:ℝ), LipschitzOnWith G (W s) (closedBall (0 : ComplexModel n) 1) := by
  let L := max (2*A) (doGradientConstant n M (M^2+2) A + 1)
  have hl : 2*A ≤ L := le_max_left _ _
  have hl' : doGradientConstant n M (M^2+2) A < L :=
    (lt_add_one _).trans_le (le_max_right _ _)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  refine ⟨⟨L * (M^2+2) / δ^n, by positivity⟩,?_⟩
  intro W hf h s hs
  have ht : s ∈ Icc a (1/2:ℝ) := ⟨by linarith [hs.1],hs.2⟩
  have hd : δ ≤ s-a := by linarith [hs.1]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,dist_eq_norm]
  change |W s x - W s y| ≤ L * (M^2+2) / δ^n * ‖x-y‖
  rw [div_mul_eq_mul_div,le_div_iff₀' (pow_pos hδ n)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hd n) (abs_nonneg _))
  have h₁ := hf.weighted_difference hn hb h ha hM hm hA hl hl' ht hy hx
  have h₂ := hf.weighted_difference hn hb h ha hM hm hA hl hl' ht hx hy
  rw [norm_sub_rev y x] at h₂
  rw [← abs_of_nonneg (pow_nonneg (hδ.le.trans hd) n), ← abs_mul,abs_le]
  exact ⟨by linarith only [h₂],h₁⟩

variable {W : ℕ → ℝ → ComplexModel n → ℝ} {V : ℝ → ComplexModel n → ℝ}
  {v : ComplexModel n → ℝ}

/-- One set of constants controls all sufficiently late approximants. -/
theorem DoApproximation.first_order (h : DoApproximation b v W V) (hn : 0 < n) (hb : 0 < b)
    {s : ℝ} (hs : s ∈ Ioo 0 (1/2 : ℝ)) :
    ∃ (M m A : ℝ) (G : ℝ≥0), 0 < M ∧ 0 < m ∧ 0 < A ∧ ∀ᶠ j in atTop,
      DoControl (W j) (s/2) M m A ∧ ∀ t ∈ Icc s (1/2 : ℝ),
        LipschitzOnWith G (W j t) (closedBall (0 : ComplexModel n) 1) ∧
        ∀ x ∈ ball (0 : ComplexModel n) 1, ‖fderiv ℝ (W j t) x‖ ≤ G := by
  have ha := half_pos hs.1
  obtain ⟨M,m,A,hM,hm,hA,hc⟩ := h.control hn hb (a := s/2) ⟨ha,(half_lt_self hs.1).trans hs.2⟩
  obtain ⟨G,hG⟩ := do_spatial_lipschitz hn hb ha hM hm hA ha
  refine ⟨M,m,A,G,hM,hm,hA,?_⟩
  filter_upwards [hc] with j hj
  refine ⟨hj,fun t ht => ?_⟩
  have hg := hG (W j) (h.flow j) hj t ⟨by linarith [ht.1],ht.2⟩
  exact ⟨hg,fun x hx => norm_fderiv_le_of_lipschitzOn ℝ (closedBall_mem_nhds_of_mem hx) hg⟩

theorem DoApproximation.lipschitz (h : DoApproximation b v W V) (hn : 0 < n) (hb : 0 < b)
    {s : ℝ} (hs : s ∈ Ioo 0 (1/2 : ℝ)) :
    ∃ G : ℝ≥0, ∀ t ∈ Icc s (1/2 : ℝ), LipschitzOnWith G (V t) (closedBall (0 : ComplexModel n) 1) := by
  obtain ⟨_,_,_,G,_,_,_,hg⟩ := h.first_order hn hb hs
  refine ⟨G,fun t ht => ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have H (z : ComplexModel n) (hz : z ∈ closedBall 0 1) :
      Tendsto (fun j => W j t z) atTop (𝓝 (V t z)) :=
    h.uniform.tendsto_at (show (t,z) ∈ doSlab n 0 from ⟨⟨hs.1.le.trans ht.1,ht.2⟩,hz⟩)
  exact le_of_tendsto ((H x hx).dist (H y hy)) (hg.mono fun j hj =>
    (hj.2 t ht).1.dist_le_mul x hx y hy)

end PDEWeak
