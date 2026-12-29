import CheegerColding.ConeError
import CheegerColding.RadialTaylor

/-!
# Taylor estimates for the quadratic potential

Adding half the squared arclength to the restricted function shifts
the second derivative by precisely the metric term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {o x y : X} {F : X → ℝ} {R : ℝ} {γ : ℝ → X}

theorem SmoothSegment.cone_taylor (h : SmoothSegment g x y γ) (hxy : UniqueInterpolation x y)
    (D : LeviCivitaData g) (o : X) (R : ℝ) (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F) :
    ENNReal.ofReal ((deriv (F ∘ γ) 1 - (F y - F x) + dist x y ^ 2/2)^2) ≤
      ENNReal.ofReal (dist x y ^ 4) * timeCost (fun z => ENNReal.ofReal (coneError D o R F z)) x y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let d := dist x y
  let G (t : ℝ) := (F ∘ γ) t + d^2/2*t^2
  have hE : ContinuousOn (fun t => coneError D o R F (γ t)) (Icc 0 1) :=
    (continuous_coneError D o R hF).comp_continuousOn h.geodesic.contMDiffOn.continuousOn
  have h' (t : ℝ) (ht : t ∈ Icc 0 1) :=
    D.hasDerivAt_deriv_comp_geodesic_of_contMDiffOn isOpen_univ hF.contMDiffOn
      h.geodesic ht (mem_univ _)
  have hG (t : ℝ) (ht : t ∈ Icc 0 1) : ∀ᶠ s in 𝓝 t,
      HasDerivAt G (deriv (F ∘ γ) s + d^2*s) s := by
    have hs' : ContDiffAt ℝ 1 (F ∘ γ) t :=
      (((hF _).of_le (by norm_num)).comp t (h.geodesic.contMDiffAt ht)).contDiffAt
    filter_upwards [hs'.eventually (by simp)] with s hs
    have hp : HasDerivAt (fun u => d^2/2*u^2) (d^2*s) s := by
      have hh := ((hasDerivAt_id' s).pow 2).const_mul (d^2/2)
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hh
      rw [show d^2*s = d^2/2*(2*s) by ring]
      exact hh
    exact (hs.differentiableAt one_ne_zero).hasDerivAt.add hp
  have hG' (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (deriv G) (deriv (deriv (F ∘ γ)) t + d^2) t := by
    have hh := (h' t ht).differentiableAt.hasDerivAt.add ((hasDerivAt_id' t).const_mul (d^2))
    rw [mul_one] at hh
    exact hh.congr_of_eventuallyEq ((hG t ht).mono fun _ hh => hh.deriv)
  have he : deriv (F ∘ γ) 1 - (F y-F x) + dist x y ^ 2/2 =
      deriv G 1 - (G 1-G 0) := by
    rw [((hG 1 ⟨zero_le_one,le_rfl⟩).self_of_nhds).deriv]
    simp only [G,d,Function.comp_apply,h.start,h.finish]
    ring
  rw [h.timeCost_eq hxy,he]
  apply taylor_time_error (d := dist x y) hE (fun _ => coneError_nonneg _ _ _ _ _)
    (fun t ht => (hG t ht).self_of_nhds.differentiableAt)
    (fun t ht => (hG' t ht).differentiableAt)
  intro t ht
  let v := mfderiv 𝓘(ℝ,ℝ) (𝓡 (m+1)) γ t 1
  have hv : g.inner (γ t) v v = d ^ 2 := by
    change inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun z : ℝ => z^2) (h.speed t ht)
  rw [(hG' t ht).deriv,(h' t ht).deriv,← hv]
  refine (abs_hessian_add_metric_le D (hF _) v).trans ?_
  rw [hv,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)

variable [ConnectedSpace X]

theorem RegularRay.cone_taylor (h : RegularRay g x y) (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ F)
    (ht : timeCost (fun z => ENNReal.ofReal (coneError D o R F z)) x y ≠ ⊤) :
    (dist x y * radialPair D x F y - (F y - F x) + dist x y ^ 2/2)^2 ≤
      dist x y ^ 4 * (timeCost (fun z => ENNReal.ofReal (coneError D o R F z)) x y).toReal := by
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd x y
  have hle := hγ.cone_taylor h.1 D o R hF
  rw [hγ.radial_deriv D hd h hF] at hle
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hle
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr

end CheegerColding