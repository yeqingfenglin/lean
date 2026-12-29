import CheegerColding.TorsionQuadratic
import CheegerColding.ConeHessian

/-!
# Bochner estimate for the Hessian of the torsion function

The auxiliary energy is the squared gradient plus twice the height.
Its Laplacian absorbs the trace terms from shifting the Hessian by the
metric, without a second derivative estimate on the cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {o : X} {F : X → ℝ} {R r ε k : ℝ} {D : LeviCivitaData g}

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem torsion_bochner_pointwise {x : X} {M : ℝ}
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F)
    (hΔ : ∀ᶠ y in 𝓝 x, D.laplacian F y = -((m:ℝ)+1)) (hE : energy D F x ≤ M) :
    2 * coneHessianSq D F x ≤ D.laplacian (fun y => energy D F y + 2*F y) x +
      2*(m:ℝ)*k^2*M := by
  have hz : D.laplacian F =ᶠ[𝓝 x] fun _ => -((m:ℝ)+1) := hΔ
  rw [coneHessianSq_eq D (hF x),D.laplacian_add (h := fun y => 2 * F y) (smooth_energy D hF)
    (contMDiff_const.mul hF),D.laplacian_const_mul]
  have he : D.laplacian F x = -((m:ℝ)+1) := hz.self_of_nhds
  unfold hessianSq
  unfold energy at hE ⊢
  rw [D.bochner_identity hF,Poincare.mvfderiv_eq_of_eventuallyEq hz,mvfderiv_const,zero_apply]
  linarith only [he,hRic x (D.gradient F x),mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 2 * (m:ℝ)*k^2 by positivity)]

set_option maxHeartbeats 850000 in
theorem TorsionTest.bochner (h : TorsionTest D o R ε F)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hR : 0 < R) (hr : 0 ≤ r) (hr' : r+6 ≤ R/4) {δ : ℝ} (hδ : 0 < δ) :
    2*δ * (∫ x in ball o r, coneHessianSq D F x ∂g.volumeMeasure) ≤
      bochnerCost fixedProfile.L ((m:ℝ)*(1+k)) *
        (∫ x in ball o (r+6), quadraticDefect D o R F x ∂g.volumeMeasure) +
      (bochnerCost fixedProfile.L ((m:ℝ)*(1+k))*δ^2 +
        (2*(m:ℝ)*k^2*torsionEnergyBound m R)^2) *
        g.volumeMeasure.real (ball o (r+6)) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨χ,hχ,hχc,_,_,hone,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff (I := 𝓡 (m+1))
    (isCompact_closedBall o (r+6)) isOpen_univ (subset_univ _)
  let A := fun x => energy D F x + 2 * F x
  let E := fun x => χ x * (1-R^2+A x)
  have hA : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ A :=
    (smooth_energy D h.smooth).add (contMDiff_const.mul h.smooth)
  have hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ E := hχ.mul (contMDiff_const.add hA)
  have he (x : X) (hx : x ∈ ball o (r+6)) : E =ᶠ[𝓝 x] fun y => 1-R^2+A y := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hx))] with y hy
    simp only [E,hy,one_mul]
  have hl (x : X) (hx : x ∈ ball o (r+6)) :
      2*coneHessianSq D F x ≤ D.laplacian E x + 2*(m:ℝ)*k^2*torsionEnergyBound m R := by
    have hy := ball_subset_ball hr' hx
    rw [D.laplacian_eq_of_eventuallyEq (he x hx),D.laplacian_const_add_at (hA x)]
    exact torsion_bochner_pointwise hRic h.smooth
      (by filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball
        (by linarith : R/4 ≤ R/2) hy)] with y hmem using h.interior y hmem)
      (h.energy_le hm hc hd hk hk' hRic hR (ball_subset_closedBall hy))
  apply (laplacian_ball_estimate D hm hc hd hk hRic hr hδ hE hχc.mul_right
    (continuous_coneHessianSq D h.smooth) (coneHessianSq_nonneg D F)
    (show 0 ≤ 2*(m:ℝ)*k^2*torsionEnergyBound m R by unfold torsionEnergyBound; positivity) hl).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ ?_) _
  · refine setIntegral_mono_on
      (integrable_ball_of_continuous ((hE.continuous.sub continuous_const).pow 2) _ _)
      (integrable_ball_of_continuous (continuous_quadraticDefect D o R h.smooth) _ _)
      measurableSet_ball ?_
    intro x hx
    rw [(he x hx).self_of_nhds,quadraticDefect]
    unfold A
    linarith only [sq_nonneg (F x - (R^2-dist o x ^ 2)/2)]
  · exact (bochnerCost_pos fixedProfile.pos.le (by positivity)).le

end CheegerColding