import InteriorCMA.Translation

/-!
# Uniform estimates on the whole interior ball

The diameter of B₁ permits the same contraction about every centre in B₁.
For the quadratic estimate we distinguish t ≤ 1/4 from larger t, as in
the proof of (4.13). For the gradient estimate, close pairs lie in a single
improved chart. For the other pairs the original Hölder seminorm suffices.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set MeasureTheory
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o x y : E} {u : E → ℝ} {α η K r D a : ℝ}

/-- The density under a change of centre and scale, without the prefactor
a⁻² used for the potential. -/
noncomputable def pull (p : E) (a : ℝ) (g : E → ℝ) (z : E) := g (p+a • z)

omit [NormedSpace ℝ E] in
theorem chart_inside (hx : x ∈ ball o (2-2*a)) :
    ball x (a*2) ⊆ ball o 2 := by
  intro z hz
  apply mem_ball.mpr
  linarith [mem_ball.mp hz, mem_ball.mp hx, dist_triangle z x o]

theorem GradientBound.chart (h : GradientBound u (ball o 2) α K)
    (ha : 0 < a) (hx : x ∈ ball o (2-2*a)) :
    GradientBound (InteriorCMA.zoom x a u) (ball 0 2) α (a^(-(1-α))*K) := by
  have hi := chart_inside hx
  exact GradientBound.zoom ha ⟨fun z hz => h.diff z (hi hz), fun p hp q hq =>
    h.holder p (hi hp) q (hi hq)⟩

omit [NormedSpace ℝ E] in
theorem in_half_chart (hx : x ∈ ball o 1) : x ∈ ball o (2-2*(1/2)) := by
  norm_num
  exact hx

theorem near_pair {p q : E} (hp : DifferentiableAt ℝ u p) (hq : DifferentiableAt ℝ u q)
    (hr : 0 < r) (hd : dist q p < r/2)
    (hg : GradientBound (InteriorCMA.zoom p (1/2) u) (ball 0 r) η D) :
    ‖fderiv ℝ u q - fderiv ℝ u p‖ ≤ (D*2^η/2) * dist q p ^ η := by
  let z := (2:ℝ) • (q-p)
  have he : p+(1/2:ℝ) • z = q := by
    dsimp [z]
    rw [smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
    abel
  have hz : dist z 0 = 2*dist q p := by
    unfold z
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      ← dist_eq_norm]
  have hm : z ∈ ball (0:E) r := mem_ball.mpr (by linarith)
  have hf := hg.holder _ (mem_ball_self hr) z hm
  have h₁ := (zoom_derivative (u := u) (p := p) (x := z) (by norm_num : (0:ℝ) < 1/2)
    (by rw [he]; exact hq)).2
  have h₂ := (zoom_derivative (u := u) (p := p) (x := 0) (by norm_num : (0:ℝ) < 1/2)
    (by simpa using hp)).2
  rw [h₁,h₂,he,smul_zero,add_zero,← smul_sub,norm_smul,hz,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg] at hf
  norm_num [Real.norm_eq_abs] at hf
  linarith

/-- Quantitative gluing of the gradient estimates. A single value of r
and a single constant D work simultaneously in all normalized charts. -/
theorem GradientBound.glue (h : GradientBound u (ball o 2) α K)
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hη : 0 ≤ η) (hr : 0 < r)
    (hcharts : ∀ p ∈ ball o 1, GradientBound (InteriorCMA.zoom p (1/2) u) (ball 0 r) η D) :
    GradientBound u (ball o 1) η (max (D*2^η/2) (K*2^α/(r/2)^η)) := by
  have hi : ball o 1 ⊆ ball o 2 := ball_subset_ball (by norm_num)
  refine ⟨fun p hp => h.diff p (hi hp), ?_⟩
  intro p hp q hq
  rcases lt_or_ge (dist q p) (r/2) with hd | hd
  · exact (near_pair (h.diff p (hi hp)) (h.diff q (hi hq)) hr hd (hcharts p hp)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hdiam : dist q p ≤ 2 := by
    linarith [mem_ball.mp hp, mem_ball.mp hq, dist_triangle_right q p o]
  have hfar := (h.holder p (hi hp) q (hi hq)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdiam hα) hK)
  apply hfar.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (show 0 ≤ dist q p ^ η by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hr).le hd hη)
    (by positivity : 0 ≤ K*2^α/(r/2)^η))
  rw [div_mul_cancel₀ _ (by positivity : (r/2)^η ≠ 0)]

end Chart

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ballMean_pull (g : E → ℝ) (p x : E) (a t : ℝ) :
    ballMean (pull p a g) t x = ballMean g (a*t) (p+a • x) := by
  simp only [ballMean, pull, smul_add, smul_smul, ← add_assoc]

/-- The two factors of a in the radial integral cancel its normalization. -/
theorem green_pull (g : E → ℝ) (p x : E) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    green (pull p a g) t x = green g (a*t) (p+a • x) := by
  let F (s : ℝ) := s * ballMean g s (p+a • x)
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) F a
  rw [smul_eq_mul, mul_zero] at hchange
  have he (s : ℝ) : s * ballMean (pull p a g) s x = a⁻¹ * F (a*s) := by
    unfold F
    rw [ballMean_pull]
    field_simp
  unfold green
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change 2/t^2 * (a⁻¹ * ∫ s in (0:ℝ)..t, F (a*s)) =
    2/(a*t)^2 * ∫ s in (0:ℝ)..a*t, F s
  rw [← hchange]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

end Shift


variable {n : ℕ} {α β K L m M a : ℝ} {o p : ComplexModel n}
    {u g : ComplexModel n → ℝ}

/-- Ball hypotheses on the density root, restricted to the centres and
radii needed in charts of size a. The Laplacian bound enters through
the first inequality in (2.7). -/
structure BallRootData (o : ComplexModel n) (g : ComplexModel n → ℝ)
    (a m M L : ℝ) : Prop where
  values : ∀ x ∈ ball o (2-a), 0 ≤ g x ∧ g x ≤ M
  radial : ∀ t, 0 < t → t ≤ a/2 → ∀ x ∈ ball o (2-a),
    IntervalIntegrable (fun s => s * ballMean g s x) volume 0 t
  submean : ∀ s, 0 < s → s ≤ a/2 → ∀ x ∈ ball o (2-a),
    m ≤ ballMean g s x ∧ g x - L*s^2/(4*((n:ℝ)+1)) ≤ ballMean g s x

/-- Rescaling the density root multiplies the Laplacian error by a². -/
theorem BallRootData.chart (h : BallRootData o g a m M L) (ha : 0 < a)
    (hp : p ∈ ball o (2-2*a)) :
    RootBound 0 (pull p a g) m M 2 (a^2*L/(8*((n:ℝ)+1))) := by
  have hin (x : ComplexModel n) (hx : x ∈ closedBall 0 1) : p+a • x ∈ ball o (2-a) := by
    have hdist : dist (p+a • x) p ≤ a := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_of_le_one_right ha.le (by simpa using hx)
    apply mem_ball.mpr
    linarith [dist_triangle (p+a • x) p o, mem_ball.mp hp]
  refine ⟨fun x hx => h.values _ (hin x hx), ?_⟩
  intro t ht ht1 x hx
  have hs : a*t ≤ a/2 := by linarith [mul_le_mul_of_nonneg_left ht1 ha.le]
  have hi := h.radial (a*t) (mul_pos ha ht) hs _ (hin x hx)
  rw [green_pull g p x ha]
  refine ⟨green_lower (mul_pos ha ht) hi (fun s hs' =>
    (h.submean s hs'.1 (hs'.2.le.trans hs) _ (hin x hx)).1), ?_⟩
  have hlow := green_quadratic_lower (mul_pos ha ht) hi (L := L/(4*((n:ℝ)+1))) (by
    intro s hs'
    rw [div_mul_eq_mul_div]
    exact (h.submean s hs'.1 (hs'.2.le.trans hs) _ (hin x hx)).2)
  unfold pull
  rw [Real.rpow_two]
  exact le_trans (le_of_eq (by field_simp; ring)) hlow

/-- The small-scale quadratic estimate on B_(2−2a). In particular, a = 1/4
gives the uniform bound required on B_(3/2) at the start of Section 4.2. -/
theorem quadratic_small_scales (o : ComplexModel n) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ,
      GradientBound u (ball o 2) α K → BallRootData o g a m M L →
      (∀ p ∈ ball o (2-2*a), GreenLaws 0 (zoom p a u) (pull p a g)) →
      ∀ t, 0 < t → t ≤ a/2 → ∀ p ∈ ball o (2-2*a),
      0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := green_error (0 : ComplexModel n) hn hα hα1 (Or.inr rfl)
    (show 0 < a^(-(1-α))*K by positivity) hm (show 0 ≤ a^2*L/(8*((n:ℝ)+1)) by positivity) M
  refine ⟨C,hC,?_⟩
  intro u g grad root laws t ht ht1 p hp
  have hest : GreenBound 0 (zoom p a u) 2 C := by
    simpa using h _ _ (laws p hp) (grad.chart ha hp) (root.chart ha hp)
  have hs : t/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  obtain ⟨hl,hu⟩ := hest (t/a) (by positivity) hs 0 (mem_closedBall_self (by norm_num))
  have hid := error_zoom u p 0 ha (t/a)
  unfold error at hid
  rw [mul_div_cancel₀ _ ha.ne', smul_zero, add_zero] at hid
  rw [hid] at hl hu
  rw [Real.rpow_two, inv_mul_le_iff₀ (by positivity : 0 < a^2)] at hu
  exact ⟨nonneg_of_mul_nonneg_right hl (by positivity),
    hu.trans_eq (by field_simp)⟩

/-- Equation (4.13) on the entire unit ball, including the endpoint t=1/2.
Large scales require only the ordinary submean and the Taylor remainder. -/
theorem quadratic_unit_ball (o : ComplexModel n) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u g : ComplexModel n → ℝ, Continuous u →
      GradientBound u (ball o 2) α K → BallRootData o g (1/2) m M L →
      (∀ p ∈ ball o 1, GreenLaws 0 (zoom p (1/2) u) (pull p (1/2) g)) →
      (∀ p ∈ ball o 1, ∀ s ∈ Ioo (0:ℝ) (1/2), u p ≤ ballMean u s p) →
      ∀ t, 0 < t → t ≤ 1/2 → ∀ p ∈ ball o 1,
      0 ≤ green u t p - u p ∧ green u t p - u p ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := quadratic_small_scales o hn hα hα1 hK hm hL M
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨max C (K*(1/4:ℝ)^(α-1)), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro u g hu grad root laws hsub t ht ht1 p hp
  rcases le_or_gt t (1/4) with hs | hs
  · have law' : ∀ p ∈ ball o (2-2*(1/2)), GreenLaws 0 (zoom p (1/2) u) (pull p (1/2) g) := by
      norm_num
      exact laws
    obtain ⟨hl,hh⟩ := h _ _ grad root law' t ht (by linarith) p (in_half_chart hp)
    exact ⟨hl,hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hi := interior_inclusion (ball_subset_closedBall hp) ht1
  have hp' := hi (mem_closedBall_self ht.le)
  have hh := green_taylor_upper hu ht hK.le (alpha_positive hn hα).le
    (fun z hz => grad.diff _ (hi hz)) (fun z hz => grad.holder p hp' _ (hi hz))
  refine ⟨sub_nonneg.mpr (green_lower ht (radial_integrable hu p t)
    (fun s hs => hsub p hp s ⟨hs.1,hs.2.trans_le ht1⟩)), ?_⟩
  apply hh.trans
  rw [show 1+α = (α-1)+2 by ring, Real.rpow_add ht, Real.rpow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hs.le (sub_nonpos.mpr hα1)) hK.le).trans
    (le_max_right _ _)) (sq_nonneg _)


/-- Uniform passage beyond the Li–Li–Zhang threshold on all of B₁.
The Green laws are needed at actual centres p and scales 16⁻ʲ/2.
Neither the improved exponent nor its seminorm depends on the centre. -/
theorem holder_unit_ball (o : ComplexModel n) (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, GradientBound u (ball o 2) α K →
      Continuous g → (∀ z ∈ ball o 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      (∀ p ∈ ball o 1, ∀ j, GreenLaws 0 (zoom p (radius j/2) u) (pull p (radius j/2) g)) →
      GradientBound u (ball o 1) η D := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨r,η,D,hr,_,hη,hη1,hD,h⟩ := holder_iteration hn hα hα1 hβ hβ1
    (show 0 < (1/2:ℝ)^(-(1-α))*K by positivity) hm M hL
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : β < (n:ℝ)*(2+β)-1 := by nlinarith
  have hη0 : 0 < η := by
    have hdiv := (div_lt_one (hβ.trans hden)).mpr hden
    linarith
  refine ⟨η,max (D*2^η/2) (K*2^α/(r/2)^η),hη,hη1,lt_of_lt_of_le
    (by positivity) (le_max_left _ _),?_⟩
  intro u g grad hg hval hf laws
  apply grad.glue (alpha_positive hn hα).le hK.le hη0.le hr
  intro p hp
  have hi (z : ComplexModel n) (hz : z ∈ ball (0 : ComplexModel n) 2) :
      p+(1/2:ℝ) • z ∈ ball o 2 :=
    chart_inside (in_half_chart hp) (zoom_mem p ha hz)
  have hgc : Continuous (pull p (1/2) g) := by unfold pull; fun_prop
  refine h _ _ (grad.chart ha (in_half_chart hp)) hgc (fun z hz => hval _ (hi z hz)) ?_ ?_
  · intro x hx y hy
    apply (hf _ (hi x hx) _ (hi y hy)).trans
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_left dist_nonneg (by norm_num)) hβ.le) hL
  · intro j
    rw [zoom_twice]
    have he : (fun z => pull p (1/2) g (radius j • z)) =
        pull p (radius j/2) g := by
      funext z
      unfold pull
      rw [smul_smul, show 1/2*radius j = radius j/2 by ring]
    rw [he,show 1/2*radius j = radius j/2 by ring]
    exact laws p hp j

end InteriorCMA
