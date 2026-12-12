import InteriorCMA.Dilation

/-!
# Finite passage through the Li–Li–Zhang threshold

The interpolation argument gives the explicit loss
δⱼ = δ / (1 + j β δ / 4). All scales here are actual dilates of the
same potential. The result reaches the high-exponent input of the
Li–Li–Zhang estimate, without assuming or proving that estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA

noncomputable def loss (α β : ℝ) (j : ℕ) : ℝ :=
  (1-α)/(1 + (j:ℝ)*β*(1-α)/4)

theorem loss_bounds {α β : ℝ} (hα : α ≤ 1) (hβ : 0 < β) (j : ℕ) :
    0 ≤ loss α β j ∧ loss α β j ≤ 1-α := by
  have h := sub_nonneg.mpr hα
  unfold loss
  exact ⟨by positivity, div_le_self h (le_add_of_nonneg_right (by positivity))⟩

theorem loss_step {α β : ℝ} (hα : α < 1) (hβ : 0 < β) (j : ℕ) :
    loss α β (j+1) = contraction (1-β/2) (loss α β j) * loss α β j := by
  have h := sub_pos.mpr hα
  unfold loss contraction
  rw [Nat.cast_add, Nat.cast_one, sub_sub_cancel]
  field_simp
  ring

theorem loss_lt {α β ε : ℝ} (hα : α ≤ 1) (hβ : 0 < β) (he : 0 < ε) :
    ∃ j : ℕ, loss α β j < ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (4/(ε*β))
  have h := sub_nonneg.mpr hα
  rw [div_lt_iff₀ (by positivity)] at hj
  refine ⟨j, (div_lt_iff₀ (by positivity : 0 < 1+(j:ℝ)*β*(1-α)/4)).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hj.le h]

noncomputable def radius (j : ℕ) : ℝ := (1/16:ℝ)^j

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_le (j : ℕ) : radius j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

variable {n : ℕ} {α β K L m M : ℝ} {R : ℝ → ℝ → ℝ}

/-- Uniform input on the nested balls. The derivative estimate is only
required when its C¹,η premise has already been established. -/
structure BootstrapData (u g : ComplexModel n → ℝ) (α β K m M L : ℝ)
    (R : ℝ → ℝ → ℝ) : Prop where
  gradient : GradientBound u (ball 0 2) α K
  continuous : Continuous g
  values : ∀ z ∈ ball 0 2, m ≤ g z ∧ g z ≤ M
  density : ∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β
  laws : ∀ j, GreenLaws 0 (zoom 0 (radius j) u) (fun z => g (radius j • z))
  smoothing : ∀ j η A, α ≤ η → η < 1 → 0 < A →
    GradientBound (zoom 0 (radius j) u) (ball 0 2) η A →
    RealSmoothing (green (zoom 0 (radius j) u)) 0 (1-η) (R η A)

theorem smaller_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) {x : E} (hx : x ∈ ball 0 2) : radius j • x ∈ ball 0 2 := by
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (radius_pos j).le]
  exact (mul_le_of_le_one_left (norm_nonneg x) (radius_le j)).trans_lt (by simpa using hx)

/-- Uniform quantitative gain at every finite stage, for the same
potential under repeated dilation. -/
theorem iterate_gradient (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hR : ∀ η A, 0 ≤ R η A) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u g : ComplexModel n → ℝ, BootstrapData u g α β K m M L R →
      GradientBound (zoom 0 (radius j) u) (ball 0 2) (1-loss α β j) D := by
  induction j with
  | zero =>
    refine ⟨K,hK,?_⟩
    intro u g data
    rw [show zoom 0 (radius 0) u = u by ext z; simp [zoom, radius]]
    simpa [loss] using data.gradient
  | succ j ih =>
    obtain ⟨A,hA,hstep⟩ := ih
    let η := 1-loss α β j
    have ha : α ≤ η := by dsimp [η]; linarith [(loss_bounds hα1 hβ j).2]
    have hnext : ∃ B : ℝ, 0 < B ∧ ∀ u g : ComplexModel n → ℝ,
        BootstrapData u g α β K m M L R →
        GradientBound (zoom 0 (radius j) u) (closedBall 0 (1/8)) (1-loss α β (j+1)) B := by
      rcases hα1.eq_or_lt with h1 | h1
      · subst α
        refine ⟨A,hA,?_⟩
        intro u g data
        have hg := hstep u g data
        have hi : closedBall (0 : ComplexModel n) (1/8) ⊆ ball 0 2 :=
          closedBall_subset_ball (by norm_num)
        simp only [loss, sub_self, zero_div, sub_zero] at hg ⊢
        exact ⟨fun z hz => hg.diff z (hi hz), fun x hx y hy =>
          hg.holder x (hi hx) y (hi hy)⟩
      have hη1 : η < 1 := by
        have h := sub_pos.mpr h1
        exact sub_lt_self _ (show 0 < loss α β j by unfold loss; positivity)
      obtain ⟨_,_,B,hB,hgain⟩ := gradient_gain (0 : ComplexModel n) hn (hα.trans_le ha) hη1
        hβ hβ1 hA hm hL M (hR η A)
      refine ⟨B,hB,?_⟩
      intro u g data
      have hgrad := hstep u g data
      have hreal := data.smoothing j η A ha hη1 hA hgrad
      have hg : Continuous (fun z => g (radius j • z)) := data.continuous.comp
        (show Continuous (fun z : ComplexModel n => radius j • z) by fun_prop)
      have hd (x : ComplexModel n) (hx : x ∈ ball 0 2) (y) (hy : y ∈ ball 0 2) :
          g (radius j • x)^n - g (radius j • y)^n ≤ L * dist y x ^ β := by
        apply (data.density _ (smaller_point j hx) _ (smaller_point j hy)).trans
        rw [dist_smul₀, Real.norm_of_nonneg (radius_pos j).le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (radius_pos j).le
          dist_nonneg) (mul_le_of_le_one_left dist_nonneg (radius_le j)) hβ.le) hL
      have hdone := hgain _ _ (data.laws j) hgrad hg (fun z hz =>
        data.values _ (smaller_point j hz)) hd hreal
      rw [loss_step h1 hβ j]
      simpa only [η, sub_sub_cancel] using hdone
    obtain ⟨B,hB,hb⟩ := hnext
    refine ⟨(1/16:ℝ)^(-(1-(1-loss α β (j+1))))*B, by positivity, ?_⟩
    intro u g data
    have hg := hb u g data
    have hi : ball (0 : ComplexModel n) ((1/16:ℝ)*2) ⊆ closedBall 0 (1/8) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    have hg' : GradientBound (zoom 0 (radius j) u) (ball 0 ((1/16:ℝ)*2))
        (1-loss α β (j+1)) B :=
      ⟨fun z hz => hg.diff z (hi hz), fun x hx y hy => hg.holder x (hi hx) y (hi hy)⟩
    have hdone := GradientBound.zoom (R := 2) (by norm_num : (0:ℝ) < 1/16) hg'
    rw [zoom_twice, show radius j * (1/16:ℝ) = radius (j+1) by
      unfold radius; rw [pow_succ]] at hdone
    exact hdone

/-- Crossing the threshold stated after Proposition 3.2. The dependence of
the radius and seminorm is uniform over the entire family of solutions. -/
theorem reach_high_exponent (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hR : ∀ η A, 0 ≤ R η A) :
    ∃ j : ℕ, ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, BootstrapData u g α β K m M L R →
      GradientBound (zoom 0 (radius j) u) (ball 0 2) η D := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)*(2+β)-1 := by nlinarith
  obtain ⟨j,hj⟩ := loss_lt hα1 hβ (show 0 < β/((n:ℝ)*(2+β)-1) by positivity)
  obtain ⟨D,hD,h⟩ := iterate_gradient hn hα hα1 hβ hβ1 hK hm M hL hR j
  exact ⟨j,1-loss α β j,D,by linarith,sub_le_self _ (loss_bounds hα1 hβ j).1,hD,h⟩

end InteriorCMA
