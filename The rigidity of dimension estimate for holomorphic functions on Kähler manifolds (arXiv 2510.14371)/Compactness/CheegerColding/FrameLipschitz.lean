import CheegerColding.ChartLocal

/-!
# Uniform Lipschitz control of harmonic coordinates
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o p x y : X} {L η : ℝ} {u : Fin (m+1) → X → ℝ}

variable [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ApproximateFrame.lipschitz (F : ApproximateFrame D o L η u)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hL : 1 ≤ L) (hx : x ∈ ball o (1/4)) (hy : y ∈ ball x 1) :
    dist (frameMap u x) (frameMap u y) ≤ (((m+1:ℕ):ℝ)*L) * dist x y := by
  obtain ⟨γ,h⟩ := smoothSegment_of_complete hc hd x y
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball o 5 := by
    have he : dist x (γ t) ≤ dist x y := by
      rw [(h.legs t ht).1]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    rw [mem_ball]
    linarith only [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_left (γ t) o x,he,dist_comm x y]
  have hL' := zero_lt_one.trans_le hL
  rw [dist_comm,dist_eq_norm,mul_assoc]
  apply norm_le_components (by positivity)
  intro i
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ (u i ∘ γ) t :=
    (h.chain_deriv ht ((F.smooth i _).mdifferentiableAt (by simp))).differentiableAt
  have hh := unit_interval_bound (show 0 ≤ L*dist x y by positivity)
    (G := fun _ => 1) continuousOn_const (fun _ => zero_le_one) hD (by
      intro t ht
      rw [mul_one]
      exact (h.velocity_le D (F.smooth i) ht).trans
        (mul_le_mul_of_nonneg_right (F.lip i _ (hb t ht)) dist_nonneg))
  change |u i y - u i x| ≤ _
  simpa [h.start,h.finish,Real.volume_Ioo] using hh

end CheegerColding