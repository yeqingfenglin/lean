import CheegerColding.RadialTaylor
import CheegerColding.TriangleIntegral

/-!
# Calibration and first variation for a selected segment
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal NNReal

def quadraticRemainder (d p : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t ^ 2 - (2*d*p*t + (d*t)^2)

theorem quadraticRemainder_deriv (d p : ℝ) {r : ℝ → ℝ} {a t : ℝ}
    (hr : HasDerivAt r a t) :
    deriv (quadraticRemainder d p r) t = 2*r t*a - 2*d*(p+d*t) := by
  have h := (hr.pow 2).sub (((hasDerivAt_id' t).const_mul (2*d*p)).add
    (((hasDerivAt_id' t).const_mul d).pow 2))
  change HasDerivAt (quadraticRemainder d p r) _ t at h
  rw [h.deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

private theorem quadraticRemainder_ac (d p : ℝ) {r : ℝ → ℝ}
    (hr : AbsolutelyContinuousOnInterval r 0 1) :
    AbsolutelyContinuousOnInterval (quadraticRemainder d p r) 0 1 := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => 2*d*p*t + (d*t)^2) := by fun_prop
  unfold quadraticRemainder
  simp only [pow_two] at hc ⊢
  exact (hr.mul hr).sub hc.contDiffOn.absolutelyContinuousOnInterval

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {x z : X} {γ : ℝ → X}

theorem SmoothSegment.error_ac (h : SmoothSegment g x z γ)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (y : X) (p : ℝ) :
    AbsolutelyContinuousOnInterval
      (quadraticRemainder (dist x z) p (fun t => (g.edist y (γ t)).toReal)) 0 1 := by
  apply quadraticRemainder_ac
  have hl : LipschitzOnWith (Real.toNNReal (dist x z)) (fun t => (g.edist y (γ t)).toReal)
      (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq,← hd,← hd,Real.coe_toNNReal _ dist_nonneg]
    have hle := abs_dist_sub_le (γ s) (γ t) y
    rw [dist_comm (γ s) y,dist_comm (γ t) y,h.metric s hs t ht,mul_comm] at hle
    exact hle
  exact hl.absolutelyContinuousOnInterval

theorem SmoothSegment.height_ac (h : SmoothSegment g x z γ)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) :
    AbsolutelyContinuousOnInterval (u ∘ γ) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact (((hu _).of_le (by norm_num)).comp t
    (h.geodesic.contMDiffAt ht)).contDiffAt.contDiffWithinAt

theorem SmoothSegment.cost_integrable (h : SmoothSegment g x z γ)
    [MeasurableSpace X] [BorelSpace X]
    (huniq : UniqueInterpolation x z)
    {F : X → ℝ≥0∞} (hF : Measurable F) {s : ℝ}
    (hsmall : timeCost F x z < ENNReal.ofReal (s^4)) :
    IntegrableOn (fun t => (F (γ t)).toReal) (Ioo (0:ℝ) 1) ∧
      (∫ t in Ioo (0:ℝ) 1, (F (γ t)).toReal) ≤ s^4 ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), F (γ t) ≠ ⊤ := by
  have hmeas : AEMeasurable (fun t => F (γ t)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    hF.comp_aemeasurable
      ((h.geodesic.contMDiffOn.continuousOn.mono Ioo_subset_Icc_self).aemeasurable
        measurableSet_Ioo)
  rw [h.timeCost_eq huniq F] at hsmall
  have hlt := (hsmall.trans_le le_top).ne
  have hfin := ae_lt_top' hmeas hlt
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hlt,?_,
    hfin.mono fun _ h₁ => h₁.ne⟩
  rw [integral_toReal hmeas hfin]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall.le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

variable [ConnectedSpace X]

/-- The radial component of the velocity defect is bounded by the total
defect. Its square only needs a radial derivative and a height derivative. -/
theorem SmoothSegment.velocity_error (h : SmoothSegment g x z γ)
    (D : LeviCivitaData g) (y : X) {u : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (t : ℝ) (ht : t ∈ Icc 0 1) (hreg : RegularRay g y (γ t)) :
    let r (s : ℝ) := (g.edist y (γ s)).toReal
    (deriv r t - dist x z * radialPair D y u (γ t))^2 ≤
      dist x z ^ 2 - 2*dist x z*deriv (u ∘ γ) t + dist x z ^ 2 * energy D u (γ t) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r (q : X) := (g.edist y q).toReal
  let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1
  let w := D.gradient u (γ t)
  let d := dist x z
  have hmd : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) r (γ t) := hreg.2
  have hunit := D.gradient_norm_le_of_distance_lipschitz zero_le_one
    (fun x z => by simpa only [one_mul] using g.abs_toReal_edist_sub_le y x z) hmd
  have hle := (D.gradient_norm_le_iff r (γ t) zero_le_one).mp hunit (v - d • w)
  rw [map_sub,map_smul,smul_eq_mul,one_mul] at hle
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hsq
  have hsp : ‖v‖ = d := h.speed t ht
  have hinner : inner ℝ v w = deriv (u ∘ γ) t := by
    rw [(h.chain_deriv ht ((hu _).mdifferentiableAt (by simp))).deriv,← D.inner_gradient,
      real_inner_comm]
    rfl
  have he : ‖w‖ ^ 2 = energy D u (γ t) := gradNorm_sq D u (γ t)
  change (deriv (r ∘ γ) t - d * radialPair D y u (γ t))^2 ≤ _
  rw [(h.chain_deriv ht hmd).deriv]
  refine hsq.trans_eq ?_
  change ‖v - d • w‖ ^ 2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,hinner,norm_smul,mul_pow,he,hsp,
    Real.norm_eq_abs,sq_abs]
  unfold d
  ring

end CheegerColding
