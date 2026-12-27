import PDEWeak.LLZScaleBT
import PDEWeak.Estimates

/-!
# Interior normalization for the high-exponent estimate

Apply the gradient improvement on charts of a common positive radius
around the inner set. Use the original Hölder modulus for pairs which
are too far apart to fit in a single chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
open Metric Set TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
variable {n : ℕ} {o p : ComplexModel n} {u f : ComplexModel n → ℝ}
  {a α β γ η D K m L r R : ℝ}
local notation "X" => ComplexModel n

/-- Returning to physical coordinates multiplies the Hölder seminorm
of the gradient by a^(1−γ). -/
theorem gradient_unzoom (ha : 0 < a)
    (hz : GradientBound (zoom p a u) (ball 0 r) γ D) :
    GradientBound u (ball p (a*r)) γ (a ^ (1-γ) * D) := by
  have hg : GradientBound (zoom p a u) (ball 0 (a⁻¹ * (a*r))) γ D := by
    rwa [inv_mul_cancel_left₀ ha.ne']
  have ht := GradientBound.zoom (inv_pos.mpr ha) hg
  rw [zoom_twice, mul_inv_cancel₀ ha.ne',
    show zoom p 1 u = (fun x => u (p+x)) by ext x; simp [zoom],
    Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv] at ht
  have hm {x : X} (hx : x ∈ ball p (a*r)) : x-p ∈ ball (0:X) (a*r) := by
    rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
  constructor
  · intro x hx
    have hd := ht.diff _ (hm hx)
    have h := hd.comp x (show DifferentiableAt ℝ (fun z : X => z-p) x by fun_prop)
    simpa only [Function.comp_def, add_sub_cancel] using h
  · intro x hx y hy
    have hh := ht.holder _ (hm hx) _ (hm hy)
    rwa [fderiv_comp_add_left, fderiv_comp_add_left, add_sub_cancel, add_sub_cancel,
      dist_sub_right] at hh

/-- Change of scale for the density Hölder constant on an open chart. -/
theorem pull_holder {s : Set X} (ha : 0 < a)
    (hmap : MapsTo (fun z => p + a • z) (ball (0:X) r) s)
    (hh : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * dist y x ^ β) :
    ∀ x ∈ ball (0:X) r, ∀ y ∈ ball (0:X) r,
      |pull p a f x - pull p a f y| ≤ L * a^β * dist y x ^ β := by
  intro x hx y hy
  have h := hh _ (hmap hx) _ (hmap hy)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le dist_nonneg, ← mul_assoc] at h
  exact h

/-- The constant works on every subset of diameter at most R having
an open 2a-ball about each of its points in the given domain. -/
theorem holder_arbitrary_on_subdomain (ha : 0 < a) (hR : 0 < R)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hK : 0 < K) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Ω : Opens X) (s : Set X),
      (∀ p ∈ s, ball p (a*2) ⊆ Ω) →
      (∀ x ∈ s, ∀ y ∈ s, dist y x ≤ R) →
      ∀ u f : X → ℝ, BTSolution Ω u f → GradientBound u Ω α K →
      (∀ z ∈ Ω, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * dist y x ^ β) →
      GradientBound u s γ D := by
  obtain ⟨D,hD,h⟩ := holder_arbitrary_from_BT (0:X) hn hα hα1 hβ hβ1 hγ hγ1
    (show 0 < a ^ (-(1-α)) * K by positivity) hm M (show 0 ≤ L * a^β by positivity)
  refine ⟨max (a ^ (1-γ) * D) (K*R^α/a^γ), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Ω s hroom hdiam u f hs grad hv hh
  have hi : s ⊆ Ω := fun p hp => hroom p hp (mem_ball_self (by positivity))
  refine ⟨fun p hp => grad.diff _ (hi hp), ?_⟩
  intro p hp q hq
  rcases lt_or_ge (dist q p) a with hd | hd
  · have hmap : MapsTo (fun z => p + a • z) (ball (0:X) 2) Ω :=
      fun _ hz => hroom p hp (zoom_mem p ha hz)
    have hb : BTSolution (interiorBall 0) (zoom p a u) (pull p a f) :=
      hs.zoom ha hmap
    have hg : GradientBound u (ball p (a*2)) α K :=
      ⟨fun z hz => grad.diff _ (hroom p hp hz), fun x hx y hy =>
        grad.holder _ (hroom p hp hx) _ (hroom p hp hy)⟩
    have hz := h _ _ hb (GradientBound.zoom ha hg) (fun _ hz => hv _ (hmap hz))
      (pull_holder ha hmap hh)
    have hq' : q ∈ ball p (a*(3/2)) := mem_ball.mpr (by linarith)
    have hnear := (gradient_unzoom ha hz).holder _ (mem_ball_self (by positivity)) _ hq'
    exact hnear.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hfar := (grad.holder p (hi hp) q (hi hq)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hdiam p hp q hq) (alpha_positive hn hα).le) hK.le)
  refine hfar.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hd hγ.le)
    (by positivity : 0 ≤ K*R^α/a^γ))
  rw [div_mul_cancel₀ _ (by positivity : a^γ ≠ 0)]

/-- Prescribed gradient exponent on any smaller concentric ball.
Only the weak equation and data on the open outer ball are required. -/
theorem holder_arbitrary_on_balls (o : X) (hr : 0 < r) (hrR : r < R)
    (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hK : 0 < K) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ u f : X → ℝ, BTSolution ⟨ball o R,isOpen_ball⟩ u f →
      GradientBound u (ball o R) α K →
      (∀ z ∈ ball o R, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o R, ∀ y ∈ ball o R, |f x - f y| ≤ L * dist y x ^ β) →
      GradientBound u (ball o r) γ D := by
  obtain ⟨D,hD,h⟩ := holder_arbitrary_on_subdomain (half_pos (sub_pos.mpr hrR))
    (show 0 < 2*r by positivity) hn hα hα1 hβ hβ1 hγ hγ1 hK hm M hL
  refine ⟨D, hD, h ⟨ball o R,isOpen_ball⟩ (ball o r) ?_ ?_⟩
  · intro p hp y hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hp, mem_ball.mp hy, dist_triangle y p o])
  · intro x hx y hy
    linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right y x o]

/-- The high-exponent hypothesis of Li–Li–Zhang permits a further gain
to any fixed exponent below one while retaining a quarter-unit margin. -/
theorem llz_gradient (o : X) (hn : 2 ≤ n)
    (hη : 1-β/((n:ℝ)*(2+β)-1) < η) (hη1 : η < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hD : 0 < D) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ u f : X → ℝ, BTSolution ⟨ball o (3/2),isOpen_ball⟩ u f →
      GradientBound u (ball o (3/2)) η D →
      (∀ z ∈ ball o (3/2), m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o (3/2), ∀ y ∈ ball o (3/2), |f x - f y| ≤ L * dist y x ^ β) →
      GradientBound u (ball o (5/4)) γ K := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : 0 < (n:ℝ)*(2+β)-1 := by nlinarith
  have hbase : 1-2/(n:ℝ) < η := by
    refine lt_of_le_of_lt (sub_le_sub_left ?_ _) hη
    rw [div_le_div_iff₀ hden (by linarith : 0 < (n:ℝ))]
    nlinarith
  exact holder_arbitrary_on_balls o (by norm_num) (by norm_num)
    hn hbase hη1.le hβ hβ1 hγ hγ1 hD hm M hL

end PDEWeak
