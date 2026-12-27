import PDEWeak.SharpIteration
import PDEWeak.Charts

/-!
# High gradient exponent with room for an interior estimate

Apply the iteration on quarter-scale charts centred throughout the
ball of radius 3/2. The smaller scales needed by the iteration all
lie in the original domain. The resulting constants are uniform in
the centre, leaving a half-unit margin around the unit ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Set MeasureTheory InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α K m L : ℝ}

private theorem chart_laws_of_mixed [NeZero n] {o p : ComplexModel n}
    {u f : ComplexModel n → ℝ} {a : ℝ}
    (hu : Continuous u) (hs : BTSolution (interiorBall o) u f)
    (grad : GradientBound u (ball o 2) α K) (hα : 0 < α)
    (hf : Continuous f) (hf0 : ∀ x ∈ ball o 2, 0 ≤ f x)
    (hmix : MixedEstimate o u (root f)) (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) :
    GreenLaws 0 (zoom p a u) (pull p a (root f)) := by
  have hg : Continuous (root f) := hf.rpow_const (fun _ => Or.inr (by positivity))
  have he : ∀ᵐ x ∂volume.restrict (ball o 2), root f x ^ n = f x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact Real.rpow_inv_natCast_pow (hf0 _ hx) (NeZero.ne n)
  have hc := hs.chart (NeZero.pos n) hu.continuousOn he
    (fun _ _ => (hg.pow n).continuousAt.upperSemicontinuousAt) hmix ha hp
  have hc' : Continuous (pull p a (root f)) := by unfold pull; fun_prop
  have hb : BallSubmean o u := psh_submean_every_ball hs.equation.1.1
  have hd := grad.chart ha hp
  apply (hc.toAnalyticInput hd hα).toLaws (by unfold zoom; fun_prop)
    (hb.chart ha hp) hd hα (fun _ _ => (hc'.pow n).continuousAt.upperSemicontinuousAt)
  intro t ht ht1 z hz
  apply green_lower ht (radial_integrable hc' z t)
  intro s hst
  rw [ballMean, setAverage_eq, smul_eq_mul]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall ?_)
  intro y hy
  have hy' := chart_inside hp (zoom_mem p ha (interior_inclusion hz ht1 (shifted_mem hst hy)))
  exact Real.rpow_nonneg (hf0 _ hy') _

private theorem quarter_glue {o : ComplexModel n} {u : ComplexModel n → ℝ}
    {η D r : ℝ} (grad : GradientBound u (ball o 2) α K)
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hη : 0 ≤ η) (hr : 0 < r)
    (hcharts : ∀ p ∈ ball o (3/2), GradientBound (zoom p (1/4) u) (ball 0 r) η D) :
    GradientBound u (ball o (3/2)) η (max (4^(-(1-η))*D) (K*3^α/(r/4)^η)) := by
  have hi : ball o (3/2) ⊆ ball o 2 := ball_subset_ball (by norm_num)
  refine ⟨fun p hp => grad.diff p (hi hp), ?_⟩
  intro p hp q hq
  rcases lt_or_ge (dist q p) (r/4) with hd | hd
  · have hg : GradientBound (zoom p (1/4) u) (ball 0 (4*(r/4))) η D := by
      rw [show 4*(r/4) = r by ring]
      exact hcharts p hp
    have ht := GradientBound.zoom (by norm_num : (0:ℝ) < 4) hg
    rw [zoom_twice, show (1/4:ℝ)*4 = 1 by norm_num,
      show zoom p 1 u = (fun x => u (p+x)) by ext x; simp [zoom]] at ht
    have hq' : q-p ∈ ball (0:ComplexModel n) (r/4) := by
      rwa [mem_ball,dist_zero_right,← dist_eq_norm]
    have hnear := ht.holder _ (mem_ball_self (by positivity)) _ hq'
    rw [fderiv_comp_add_left, fderiv_comp_add_left, add_sub_cancel, add_zero,
      dist_zero_right, ← dist_eq_norm q p] at hnear
    exact hnear.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hdiam : dist q p ≤ 3 := by
    linarith [mem_ball.mp hp,mem_ball.mp hq,dist_triangle_right q p o]
  have hfar := (grad.holder p (hi hp) q (hi hq)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdiam hα) hK)
  apply hfar.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (show 0 ≤ dist q p ^ η by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hη)
    (by positivity : 0 ≤ K*3^α/(r/4)^η))
  rw [div_mul_cancel₀ _ (by positivity : (r/4)^η ≠ 0)]

/-- The gradient exponent exceeds the Li–Li–Zhang threshold on the
larger ball, with the physical mixed trace estimate as input. -/
theorem holder_three_halves_of_mixed (o : ComplexModel n) {β : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
      ∀ u f : ComplexModel n → ℝ, Continuous u → BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      Continuous f → (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      MixedEstimate o u (root f) → GradientBound u (ball o (3/2)) η D := by
  let _ : NeZero n := ⟨by omega⟩
  have ha : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨r,η,D,hr,_,hη,hη1,hD,h⟩ := InteriorCMA.Sharp.holder_iteration hn hα hα1 hβ hβ1
    (show 0 < (1/4:ℝ)^(-(1-α))*K by positivity) (Real.rpow_pos_of_pos hm (n:ℝ)⁻¹)
    (M ^ (n:ℝ)⁻¹) hL
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : β < (n:ℝ)*(2+β)-1 := by nlinarith
  have hη0 : 0 < η := by
    have hdiv := (div_lt_one (hβ.trans hden)).mpr hden
    linarith
  refine ⟨η,max (4^(-(1-η))*D) (K*3^α/(r/4)^η),hη,hη1,
    lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro u f hu hs grad hf hv hh hmix
  have hf0 (x : ComplexModel n) (hx : x ∈ ball o 2) := hm.le.trans (hv _ hx).1
  have hroot : Continuous (root f) := hf.rpow_const (fun _ => Or.inr (by positivity))
  apply quarter_glue grad (alpha_positive hn hα).le hK.le hη0.le hr
  intro p hp
  have hp' : p ∈ ball o (2-2*(1/4)) := by norm_num; exact hp
  have hi (z : ComplexModel n) (hz : z ∈ ball (0:ComplexModel n) 2) :
      p + (1/4:ℝ) • z ∈ ball o 2 := chart_inside hp' (zoom_mem p ha hz)
  have hc : Continuous (pull p (1/4) (root f)) := by unfold pull; fun_prop
  refine h _ _ (grad.chart ha hp') hc ?_ ?_ ?_
  · intro z hz
    exact ⟨Real.rpow_le_rpow hm.le (hv _ (hi z hz)).1 (by positivity),
      Real.rpow_le_rpow (hf0 _ (hi z hz)) (hv _ (hi z hz)).2 (by positivity)⟩
  · intro x hx y hy
    unfold pull root
    rw [Real.rpow_inv_natCast_pow (hf0 _ (hi x hx)) (NeZero.ne n),
      Real.rpow_inv_natCast_pow (hf0 _ (hi y hy)) (NeZero.ne n)]
    apply ((le_abs_self _).trans (hh _ (hi x hx) _ (hi y hy))).trans
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_left dist_nonneg (by norm_num)) hβ.le) hL
  · intro j
    rw [zoom_twice]
    have he : (fun z => pull p (1/4) (root f) (radius j • z)) =
        pull p (1/4*radius j) (root f) := by
      funext z
      unfold pull
      rw [smul_smul]
    rw [he]
    exact chart_laws_of_mixed hu hs grad (alpha_positive hn hα) hf hf0 hmix
      (mul_pos ha (radius_pos j)) (ball_subset_ball
        (show (3:ℝ)/2 ≤ 2-2*(1/4*radius j) by linarith [radius_le j]) hp)

end PDEWeak
