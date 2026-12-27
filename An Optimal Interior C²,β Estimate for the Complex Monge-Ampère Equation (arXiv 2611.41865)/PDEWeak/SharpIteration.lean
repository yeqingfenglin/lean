import PDEWeak.SharpGain

/-!
# Geometric improvement of the gradient exponent

At each step the deficit from one is multiplied by 1 - β/2. The same
solution is rescaled on nested balls. The number of steps, final radius
and gradient bound are uniform over all admissible solutions.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
namespace InteriorCMA.Sharp

noncomputable def loss (α β : ℝ) (j : ℕ) : ℝ := (1-β/2)^j * (1-α)

theorem loss_bounds {α β : ℝ} (hα : α ≤ 1) (hβ : 0 < β) (hβ1 : β < 1) (j : ℕ) :
    0 ≤ loss α β j ∧ loss α β j ≤ 1-α := by
  have h := sub_nonneg.mpr hα
  have hb : 0 ≤ 1-β/2 := by linarith
  exact ⟨mul_nonneg (pow_nonneg hb _) h,
    mul_le_of_le_one_left h (pow_le_one₀ hb (by linarith))⟩

theorem loss_step (α β : ℝ) (j : ℕ) :
    loss α β (j+1) = (1-β/2) * loss α β j := by
  unfold loss
  rw [pow_succ', mul_assoc]

theorem loss_lt {α β ε : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (he : 0 < ε) :
    ∃ j : ℕ, loss α β j < ε := by
  have h : Tendsto (loss α β) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => (1-β/2)^j * (1-α)) atTop (𝓝 0)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-β/2)
        (by linarith)).mul_const (1-α)
  exact (h.eventually (gt_mem_nhds he)).exists

variable {n : ℕ} {α β K L m M : ℝ}

/-- The initial gradient control and the Green identities on all dilates. -/
structure BootstrapData (u g : ComplexModel n → ℝ) (α β K m M L : ℝ) : Prop where
  gradient : GradientBound u (ball 0 2) α K
  continuous : Continuous g
  values : ∀ z ∈ ball 0 2, m ≤ g z ∧ g z ≤ M
  density : ∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β
  laws : ∀ j, GreenLaws 0 (zoom 0 (radius j) u) (fun z => g (radius j • z))

/-- Uniform quantitative gain at every finite stage, for the same
potential under repeated dilation. -/
theorem iterate_gradient (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u g : ComplexModel n → ℝ, BootstrapData u g α β K m M L →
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
    have ha : α ≤ η := by dsimp [η]; linarith [(loss_bounds hα1 hβ hβ1 j).2]
    have hnext : ∃ B : ℝ, 0 < B ∧ ∀ u g : ComplexModel n → ℝ,
        BootstrapData u g α β K m M L →
        GradientBound (zoom 0 (radius j) u) (closedBall 0 (1/8)) (1-loss α β (j+1)) B := by
      rcases hα1.eq_or_lt with h1 | h1
      · subst α
        refine ⟨A,hA,?_⟩
        intro u g data
        have hg := hstep u g data
        have hi : closedBall (0 : ComplexModel n) (1/8) ⊆ ball 0 2 :=
          closedBall_subset_ball (by norm_num)
        simp only [loss, sub_self, mul_zero, sub_zero] at hg ⊢
        exact ⟨fun z hz => hg.diff z (hi hz), fun x hx y hy =>
          hg.holder x (hi hx) y (hi hy)⟩
      have hη1 : η < 1 := by
        have h := sub_pos.mpr h1
        have hb : 0 < 1-β/2 := by linarith
        exact sub_lt_self _ (show 0 < loss α β j by unfold loss; positivity)
      obtain ⟨_,_,B,hB,hgain⟩ := sharp_gradient_gain (0 : ComplexModel n) hn (hα.trans_le ha) hη1
        hβ hβ1 hA hm hL M
      refine ⟨B,hB,?_⟩
      intro u g data
      have hgrad := hstep u g data
      have hg : Continuous (fun z => g (radius j • z)) := data.continuous.comp
        (show Continuous (fun z : ComplexModel n => radius j • z) by fun_prop)
      have hd (x : ComplexModel n) (hx : x ∈ ball 0 2) (y) (hy : y ∈ ball 0 2) :
          g (radius j • x)^n - g (radius j • y)^n ≤ L * dist y x ^ β := by
        apply (data.density _ (smaller_point j hx) _ (smaller_point j hy)).trans
        rw [dist_smul₀, Real.norm_of_nonneg (radius_pos j).le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (radius_pos j).le
          dist_nonneg) (mul_le_of_le_one_left dist_nonneg (radius_le j)) hβ.le) hL
      have hdone := hgain _ _ (data.laws j) hgrad hg (fun z hz =>
        data.values _ (smaller_point j hz)) hd
      rw [loss_step α β j]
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
    (hL : 0 ≤ L) :
    ∃ j : ℕ, ∃ η D : ℝ, 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, BootstrapData u g α β K m M L →
      GradientBound (zoom 0 (radius j) u) (ball 0 2) η D := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)*(2+β)-1 := by nlinarith
  obtain ⟨j,hj⟩ := loss_lt (α := α) hβ hβ1 (show 0 < β/((n:ℝ)*(2+β)-1) by positivity)
  obtain ⟨D,hD,h⟩ := iterate_gradient hn hα hα1 hβ hβ1 hK hm M hL j
  exact ⟨j,1-loss α β j,D,by linarith,sub_le_self _ (loss_bounds hα1 hβ hβ1 j).1,hD,h⟩

/-- The finite gain on a physical subball for the original solution,
using only the qualitative Green identities on its dilates. -/
theorem holder_iteration {n : ℕ} {α β K L m : ℝ}
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) :
    ∃ r η D : ℝ, 0 < r ∧ r ≤ 2 ∧ 1-β/((n:ℝ)*(2+β)-1) < η ∧ η ≤ 1 ∧ 0 < D ∧
    ∀ u g : ComplexModel n → ℝ, GradientBound u (ball 0 2) α K →
      Continuous g → (∀ z ∈ ball 0 2, m ≤ g z ∧ g z ≤ M) →
      (∀ x ∈ ball 0 2, ∀ y ∈ ball 0 2, g x ^ n - g y ^ n ≤ L * dist y x ^ β) →
      (∀ j, GreenLaws 0 (zoom 0 (radius j) u) (fun z => g (radius j • z))) →
      GradientBound u (ball 0 r) η D := by
  obtain ⟨j,η,D,hη,hη1,hD,h⟩ := reach_high_exponent hn hα hα1 hβ hβ1 hK hm M hL
  have hr := radius_pos j
  refine ⟨radius j*2,η,(radius j)⁻¹^(-(1-η))*D, by positivity,
    by linarith [radius_le j],hη,hη1,by positivity,?_⟩
  intro u g grad hg hv hf laws
  have hzoom := h u g ⟨grad,hg,hv,hf,laws⟩
  have h₁ : GradientBound (zoom 0 (radius j) u)
      (ball 0 ((radius j)⁻¹ * (radius j*2))) η D := by
    rwa [inv_mul_cancel_left₀ hr.ne']
  have h₂ := GradientBound.zoom (inv_pos.mpr hr) h₁
  rw [zoom_twice, mul_inv_cancel₀ hr.ne', show zoom 0 1 u = u by ext x; simp [zoom]] at h₂
  exact h₂

end InteriorCMA.Sharp
