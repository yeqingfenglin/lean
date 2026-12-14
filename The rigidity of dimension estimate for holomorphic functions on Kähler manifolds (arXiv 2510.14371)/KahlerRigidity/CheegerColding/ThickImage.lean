import KahlerRigidity.CheegerColding.SourceRank
import KahlerRigidity.CheegerColding.RegularPerturbation
import KahlerRigidity.CheegerColding.HolomorphicImage

/-!
# A target ball in the image after a small regular perturbation

Choose the regular point in an open set on which the original tuple already
maps well inside the target ball. A perturbation of half the allowed size
keeps the point inside and the boundary outside, so the image covers the ball.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Filter Metric
open scoped Manifold Topology

/-- A separated polynomial-growth tuple can be perturbed within its growth
space to cover a definite target ball, with control on a larger source ball. -/
theorem thick_image {n d : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
    (ht : ∀ y : X, ThreeCircle y (holomorphicAlgebra n))
    (hc : ∀ z : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z,
      dist (chartAt (Fin n → ℂ) z y) (chartAt (Fin n → ℂ) z z) ≤ M * dist z y)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d))
    {f : X → Fin n → ℂ} (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    {q z : X} {a : Fin n → ℂ} {R L δ : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hδ : 0 < δ)
    (hsub : closedBall z R ⊆ closedBall q L)
    (hcenter : dist (f z) a < δ/4)
    (hsep : ∀ y ∈ sphere z R, 3*δ ≤ dist (f y) a) :
    ∃ F : X → Fin n → ℂ, (∀ j, (fun y => F y j) ∈ O n p d) ∧
      (∀ y ∈ closedBall q L, dist (F y) (f y) ≤ δ) ∧ ball a δ ⊆ F '' ball z R := by
  let U := ball z R ∩ f ⁻¹' ball a (δ/2)
  have ho : IsOpen U :=
    isOpen_ball.inter (isOpen_ball.preimage (differentiable_of_coordinates hf).continuous)
  have hz : z ∈ U := ⟨mem_ball_self hR, mem_ball.mpr (by linarith)⟩
  obtain ⟨x,g,hx,hg,hreg⟩ := full_source_rank ht hc hsize ho ⟨z,hz⟩
  obtain ⟨F,hF,hinv,hclose⟩ := regular_perturbation f g hf hg x hreg q L (δ/2) hL (half_pos hδ)
  refine ⟨F,hF,fun y hy => (hclose y hy).trans (half_le_self hδ.le),
    holomorphic_image_ball (differentiable_of_coordinates hF) ?_ ⟨x,hx.1,?_,hinv⟩⟩
  · intro y hy h
    have hdist := hclose y (hsub (sphere_subset_closedBall hy))
    rw [dist_comm] at hdist
    linarith only [dist_triangle (f y) (F y) a, hdist, hsep y hy, mem_ball.mp h, hδ]
  · have hx' := hclose x (hsub (ball_subset_closedBall hx.1))
    exact mem_ball.mpr ((dist_triangle (F x) (f x) a).trans_lt
      ((add_lt_add_of_le_of_lt hx' (mem_ball.mp hx.2)).trans_eq (add_halves δ)))

end KahlerRigidity.CheegerColding

