import CheegerColding.RadialCost
import CheegerColding.SegmentDerivative
import CheegerColding.HarmonicEnergy
import PoincareLib.Geometry.Riemannian.Comparison.Hessian.Geodesic

/-!
# Taylor error along a minimizing segment

Integrate the derivative of t F′(t) − F(t). The endpoint remainder is
controlled by the time average of the squared Hessian. On a regular ray
the endpoint derivative will be identified with the distance pairing.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

theorem taylor_time_error {F e : ℝ → ℝ} {d : ℝ}
    (he : ContinuousOn e (Icc 0 1)) (hn : ∀ t, 0 ≤ e t)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F t)
    (hF' : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (deriv F) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv (deriv F) t| ≤ d^2 * Real.sqrt (e t)) :
    ENNReal.ofReal ((deriv F 1 - (F 1-F 0))^2) ≤
      ENNReal.ofReal (d^4) * ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (e t) := by
  let H (t : ℝ) := t * deriv F t - F t
  have hh (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt H (t * deriv (deriv F) t) t := by
    have h := ((hasDerivAt_id' t).mul (hF' t ht).hasDerivAt).sub (hF t ht).hasDerivAt
    change HasDerivAt H (1*deriv F t+t*deriv (deriv F) t-deriv F t) t at h
    rw [show 1*deriv F t+t*deriv (deriv F) t-deriv F t = t*deriv (deriv F) t by ring] at h
    exact h
  have hc : ContinuousOn H (Icc 0 1) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hle (t : ℝ) (ht : t ∈ Ioo 0 1) : |deriv H t| ≤ d^2 * Real.sqrt (e t) := by
    rw [(hh t (Ioo_subset_Icc_self ht)).deriv,abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans (hb t (Ioo_subset_Icc_self ht))
  have h := unit_interval_power (G := fun t => Real.sqrt (e t)) (sq_nonneg d) hc he.sqrt
    (fun _ => Real.sqrt_nonneg _) (fun t ht => (hh t (Ioo_subset_Icc_self ht)).differentiableAt)
    hle 2
  have heq : H 0 - H 1 = -(deriv F 1 - (F 1-F 0)) := by unfold H; ring
  rw [heq, abs_neg, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs,
    ← ENNReal.ofReal_pow (sq_nonneg _) 2, show (d^2)^2 = d^4 by ring] at h
  simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (hn _)] using h

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {x y : X} {γ : ℝ → X}

theorem SmoothSegment.timeCost_eq (h : SmoothSegment g x y γ) (hu : UniqueInterpolation x y)
    (f : X → ℝ≥0∞) :
    timeCost f x y = ∫⁻ t in Ioo (0:ℝ) 1, f (γ t) ∂volume := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hl := h.legs t (Ioo_subset_Icc_self ht)
  exact segmentMinimum_eq f hl.1 hl.2 (hu t ht.1 ht.2)

theorem SmoothSegment.chain_deriv (h : SmoothSegment g x y γ) {u : X → ℝ} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hu : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) u (γ t)) :
    HasDerivAt (u ∘ γ)
      (mvfderiv (𝓡 (m+1)) u (γ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1)) t :=
  (hu.hasMFDerivAt.comp t
    ((h.geodesic.contMDiffAt ht).mdifferentiableAt one_ne_zero).hasMFDerivAt).hasFDerivAt.hasDerivAt

theorem SmoothSegment.taylor (h : SmoothSegment g x y γ) (hxy : UniqueInterpolation x y)
    (D : LeviCivitaData g) {u : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u) :
    ENNReal.ofReal ((deriv (u ∘ γ) 1 - (u y - u x))^2) ≤
      ENNReal.ofReal (dist x y ^ 4) * timeCost (fun z => ENNReal.ofReal (splittingError D u z)) x y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hE : ContinuousOn (fun t => splittingError D u (γ t)) (Icc 0 1) :=
    (continuous_splittingError D hu).comp_continuousOn h.geodesic.contMDiffOn.continuousOn
  have h' (t : ℝ) (ht : t ∈ Icc 0 1) :=
    D.hasDerivAt_deriv_comp_geodesic_of_contMDiffOn isOpen_univ hu.contMDiffOn
      h.geodesic ht (mem_univ _)
  rw [h.timeCost_eq hxy]
  have hsub : u y - u x = (u ∘ γ) 1 - (u ∘ γ) 0 := by simp [h.start,h.finish]
  rw [hsub]
  apply taylor_time_error (d := dist x y) hE (fun _ => splittingError_nonneg _ _ _)
    (fun t ht => (h.chain_deriv ht ((hu _).mdifferentiableAt (by simp))).differentiableAt)
    (fun t ht => (h' t ht).differentiableAt)
  intro t ht
  let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1
  have hv : g.inner (γ t) v v = dist x y ^ 2 := by
    change inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun z : ℝ => z^2) (h.speed t ht)
  rw [(h' t ht).deriv,mul_comm (dist x y ^ 2)]
  refine (D.abs_hessian_quadratic_le_normSq (hu _) v).trans ?_
  rw [hv]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)

end CheegerColding
