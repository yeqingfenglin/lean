import CheegerColding.TorsionBochner

/-!
# The combined quadratic approximation estimate

One continuous error controls the Hessian on the joining segments and
the values at their endpoints. The radial velocity term has only
almost everywhere regularity and is estimated separately.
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

def coneError (D : LeviCivitaData g) (o : X) (R : ℝ) (F : X → ℝ) (x : X) :=
  (F x - (R^2-dist o x ^ 2)/2)^2 + coneHessianSq D F x

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem coneError_nonneg (D : LeviCivitaData g) (o : X) (R : ℝ) (F : X → ℝ) (x : X) :
    0 ≤ coneError D o R F x :=
  add_nonneg (sq_nonneg _) (coneHessianSq_nonneg _ _ _)

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_coneError (D : LeviCivitaData g) (o : X) (R : ℝ)
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F) : Continuous (coneError D o R F) := by
  unfold coneError
  apply Continuous.add _ (continuous_coneHessianSq D hF)
  have := hF.continuous
  fun_prop

def coneMomentBound (m : ℕ) (k R r ε δ : ℝ) (μ : Measure X) (o : X) :=
  let B := bochnerCost fixedProfile.L ((m:ℝ)*(1+k))
  (2*δ+B) * (torsionCost m R * (torsionMomentBound m k R ε μ o + ε * μ.real (ball o R))) +
    (B*δ^2 + (2*(m:ℝ)*k^2*torsionEnergyBound m R)^2) * μ.real (ball o (r+6))

set_option maxHeartbeats 600000 in
theorem TorsionTest.integral_coneError (h : TorsionTest D o R ε F)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (hR : 0 < R) (he : 0 ≤ ε) (hr : 0 ≤ r) (hr' : r+6 ≤ R/4) {δ : ℝ} (hδ : 0 < δ) :
    2*δ * (∫ x in ball o r, coneError D o R F x ∂g.volumeMeasure) ≤
      coneMomentBound m k R r ε δ g.volumeMeasure o := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let f := fun x => (F x - (R^2-dist o x ^ 2)/2)^2
  have hf : Continuous f := by
    have := h.smooth.continuous
    unfold f
    fun_prop
  have hi : IntegrableOn f (ball o r) μ := integrable_ball_of_continuous hf _ _
  have hj : IntegrableOn (coneHessianSq D F) (ball o r) μ :=
    integrable_ball_of_continuous (continuous_coneHessianSq D h.smooth) _ _
  have hq : IntegrableOn (quadraticDefect D o R F) (ball o (r+6)) μ :=
    integrable_ball_of_continuous (continuous_quadraticDefect D o R h.smooth) _ _
  have hb : (∫ x in ball o r, f x ∂μ) ≤ ∫ x in ball o (r+6), quadraticDefect D o R F x ∂μ := by
    have hsub := ball_subset_ball (x := o) (by linarith : r ≤ r+6)
    refine (integral_mono hi (hq.mono_set hsub)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _))).trans ?_
    exact setIntegral_mono_set hq (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _)
      (sq_nonneg _)) (Eventually.of_forall fun _ hx => hsub hx)
  have hbo := h.bochner hm hc hd hk hk' hRic hR hr hr' hδ
  have hu := h.integral_quadratic hm hc hd hk hk' hRic hR he hr'
  have hB := bochnerCost_pos fixedProfile.pos.le (by positivity : 0 ≤ (m:ℝ)*(1+k))
  unfold coneError
  rw [integral_add hi hj]
  unfold coneMomentBound
  dsimp only
  unfold μ at hb
  linarith only [hbo,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*δ),
    mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 2*δ+bochnerCost fixedProfile.L ((m:ℝ)*(1+k)))]

end CheegerColding