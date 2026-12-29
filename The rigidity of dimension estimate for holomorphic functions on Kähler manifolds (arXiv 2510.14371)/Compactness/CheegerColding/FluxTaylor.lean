import CheegerColding.RadialTaylor

/-!
# First-order error from the Hessian integrated along a segment

For the dyadic argument the cost must be a first power of the
Hessian. We simultaneously control the two endpoint derivatives,
the height increment and the change in the squared gradient.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

theorem unit_interval_bound {F G : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hG : ContinuousOn G (Icc 0 1)) (hG0 : ∀ t, 0 ≤ G t)
    (hD : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ F t)
    (hbound : ∀ t ∈ Icc 0 1, |deriv F t| ≤ d * G t) :
    |F 1 - F 0| ≤ d * (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (G t)).toReal := by
  have hi : IntegrableOn G (Ioo (0:ℝ) 1) := hG.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hG0)
  have ha := unit_interval_power hd
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) hG hG0
    (fun t ht => hD _ (Ioo_subset_Icc_self ht))
    (fun t ht => hbound _ (Ioo_subset_Icc_self ht)) 1
  simp only [pow_one] at ha
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hf ▸ ENNReal.ofReal_ne_top)) ha
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_sub_comm] at hb

theorem first_order_segment_bound {F G : ℝ → ℝ} {d : ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hG0 : ∀ t, 0 ≤ G t)
    (hF : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ F t)
    (hD : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ (deriv F) t)
    (hb : ∀ t ∈ Icc 0 1, |deriv (deriv F) t| ≤ d^2 * G t) :
    let T := (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (G t)).toReal
    |deriv F 1 - deriv F 0| ≤ d^2*T ∧
      |F 1 - F 0 - deriv F 0| ≤ d^2*T := by
  let H (t : ℝ) := (1-t)*deriv F t + F t
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt H ((1-t)*deriv (deriv F) t) t := by
    have h := (((hasDerivAt_id' t).const_sub 1).mul (hD t ht).hasDerivAt).add (hF t ht).hasDerivAt
    change HasDerivAt H (-1*deriv F t + (1-t)*deriv (deriv F) t + deriv F t) t at h
    rw [show -1*deriv F t + (1-t)*deriv (deriv F) t + deriv F t =
      (1-t)*deriv (deriv F) t by ring] at h
    exact h
  refine ⟨unit_interval_bound (sq_nonneg d) hG hG0 hD hb,?_⟩
  have he : F 1 - F 0 - deriv F 0 = H 1 - H 0 := by unfold H; ring
  rw [he]
  apply unit_interval_bound (sq_nonneg d) hG hG0 (fun t ht => (hh t ht).differentiableAt)
  intro t ht
  rw [(hh t ht).deriv,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans (hb t ht)

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {p x : X} {γ : ℝ → X} {u E : X → ℝ} {M : ℝ}

theorem gradNorm_energy_le (D : LeviCivitaData g) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (x : X) :
    g.tangentNorm x (D.gradient (energy D u) x) ≤
      2 * g.tangentNorm x (D.gradient u x) * Real.sqrt (hessianSq D u x) := by
  have h : energy D (energy D u) x ≤ 4 * energy D u x * hessianSq D u x :=
    D.gradient_normSq_gradient_normSq_le (hu x)
  have hi : 0 ≤ g.tangentNorm x (D.gradient u x) := Real.sqrt_nonneg _
  have he : (g.tangentNorm x (D.gradient (energy D u) x))^2 ≤
      (2 * g.tangentNorm x (D.gradient u x) * Real.sqrt (hessianSq D u x))^2 := by
    rw [mul_pow,mul_pow,gradNorm_sq,gradNorm_sq,Real.sq_sqrt (hessianSq_nonneg _ _ _)]
    norm_num
    exact h
  exact le_of_sq_le_sq he (by positivity)

theorem SmoothSegment.velocity_le (h : SmoothSegment g p x γ)
    (D : LeviCivitaData g) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |deriv (u ∘ γ) t| ≤ g.tangentNorm (γ t) (D.gradient u (γ t)) * dist p x := by
  rw [(h.chain_deriv ht ((hu _).mdifferentiableAt (by simp))).deriv,← h.speed t ht]
  exact D.abs_mvfderiv_le_gradient_norm _ _ _

theorem SmoothSegment.energy_change (h : SmoothSegment g p x γ) (hpx : UniqueInterpolation p x)
    (D : LeviCivitaData g) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hM : 0 ≤ M) (he : Continuous E) (hn : ∀ y, 0 ≤ E y)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, g.tangentNorm (γ t) (D.gradient u (γ t)) ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Real.sqrt (hessianSq D u (γ t)) ≤ E (γ t)) :
    |energy D u x - energy D u p| ≤
      2*M*dist p x * (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal := by
  have hs := smooth_energy D hu
  have hi := he.comp_continuousOn h.geodesic.contMDiffOn.continuousOn
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :=
    (h.chain_deriv ht ((hs _).mdifferentiableAt (by simp))).differentiableAt
  have ht := unit_interval_bound (show 0 ≤ 2*M*dist p x by positivity) hi
    (fun t => hn _) hd (by
      intro t ht
      apply (h.velocity_le D hs ht).trans
      rw [mul_right_comm (2*M)]
      exact mul_le_mul_of_nonneg_right ((gradNorm_energy_le D hu _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hl t ht) (by norm_num))
          (hb t ht) (Real.sqrt_nonneg _) (by positivity))) dist_nonneg)
  rw [h.timeCost_eq hpx]
  simpa only [Function.comp_apply,h.finish,h.start] using ht

theorem SmoothSegment.first_order (h : SmoothSegment g p x γ) (hpx : UniqueInterpolation p x)
    (D : LeviCivitaData g) (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    (he : Continuous E) (hn : ∀ y, 0 ≤ E y)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Real.sqrt (hessianSq D u (γ t)) ≤ E (γ t)) :
    let T := (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal
    |deriv (u ∘ γ) 1 - deriv (u ∘ γ) 0| ≤ dist p x ^ 2 * T ∧
      |u x - u p - deriv (u ∘ γ) 0| ≤ dist p x ^ 2 * T := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h' (t : ℝ) (ht : t ∈ Icc 0 1) :=
    D.hasDerivAt_deriv_comp_geodesic_of_contMDiffOn isOpen_univ hu.contMDiffOn
      h.geodesic ht (mem_univ _)
  have H := first_order_segment_bound (d := dist p x)
    (he.comp_continuousOn h.geodesic.contMDiffOn.continuousOn) (fun _ => hn _)
    (fun t ht => (h.chain_deriv ht ((hu _).mdifferentiableAt (by simp))).differentiableAt)
    (fun t ht => (h' t ht).differentiableAt) (by
      intro t ht
      let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1
      have hv : g.inner (γ t) v v = dist p x ^ 2 := by
        change inner ℝ v v = _
        rw [real_inner_self_eq_norm_sq]
        exact congrArg (fun z : ℝ => z^2) (h.speed t ht)
      rw [(h' t ht).deriv,mul_comm (dist p x ^ 2)]
      exact (D.abs_hessian_quadratic_le_normSq (hu _) v).trans
        (by rw [hv]; exact mul_le_mul_of_nonneg_right (hb t ht) (sq_nonneg _)))
  rw [h.timeCost_eq hpx]
  simpa only [Function.comp_apply,h.finish,h.start] using H

end CheegerColding
