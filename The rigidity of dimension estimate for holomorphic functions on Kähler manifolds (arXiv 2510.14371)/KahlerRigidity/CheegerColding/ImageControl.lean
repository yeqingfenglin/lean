import KahlerRigidity.CheegerColding.MovingCenter

/-!
# Lipschitz control after perturbing a normalized tuple

The sup norm controls each component on the normalization ball.
The three-circle estimate transfers this bound to a concentric ball
of twice the desired radius before applying the interior gradient bound.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Metric

/-- One Lipschitz constant in rescaled units works for every center, scale,
and perturbation of the indicated size within the growth space. -/
theorem image_control {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
    (hc : UniformGradient A) (ht : ∀ x, ThreeCircle x A) (p : X) (n d : ℕ)
    (L δ : ℝ) (hL : 1 ≤ L) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : X) (r : ℝ), 0 < r → ∀ (f F : X → Fin n → ℂ),
      (∀ j, (fun y => f y j) ∈ growthSpace A p d) →
      (∀ j, (fun y => F y j) ∈ growthSpace A p d) →
      (∀ j y, dist q y ≤ r → ‖f y j‖ ≤ 1) →
      (∀ y ∈ closedBall q r, dist (F y) (f y) ≤ δ) →
      ∀ y ∈ ball q (r*L), ∀ z ∈ ball q (r*L),
        dist (F y) (F z) ≤ C/r * dist y z := by
  obtain ⟨C,hC,hgrad⟩ := hc
  have hl := zero_lt_one.trans_le hL
  let M := (δ+1) * (2*L)^d
  have hM : 0 < M := by unfold M; positivity
  refine ⟨C*M/L, by positivity, ?_⟩
  intro q r hr f F _ hF hn he y hy z hz
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  have hg := hF j
  rw [growthSpace_center_eq A p q] at hg
  have hlocal (w : X) (hw : dist q w ≤ r) : ‖F w j‖ ≤ δ+1 := by
    have hclose := (dist_le_pi_dist (F w) (f w) j).trans
      (he w (mem_closedBall.mpr ((dist_comm _ _).trans_le hw)))
    have hd := dist_triangle (F w j) (f w j) 0
    rw [dist_zero_right, dist_zero_right] at hd
    exact hd.trans (add_le_add hclose (hn j w hw))
  have hbig (w : X) (hw : dist q w ≤ 2*(r*L)) : ‖F w j‖ ≤ M := by
    rw [show 2*(r*L) = r*(2*L) by ring] at hw
    exact (ht q).rescale hg hr (show 0 < δ + 1 by positivity) hlocal
      (show 1 ≤ 2*L by linarith) hw
  refine (hgrad q _ hg.1 (r*L) M (mul_pos hr hl) hM hbig y z
    ((dist_comm _ _).trans_le (mem_ball.mp hy).le)
    ((dist_comm _ _).trans_le (mem_ball.mp hz).le)).trans_eq ?_
  field_simp

end KahlerRigidity.CheegerColding
