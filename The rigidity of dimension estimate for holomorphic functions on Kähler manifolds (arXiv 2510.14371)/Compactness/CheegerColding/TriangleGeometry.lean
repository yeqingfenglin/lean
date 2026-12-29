import CheegerColding.SegmentCalibration

/-!
# Squared distances along a nearly calibrated segment

A good triangle controls the first variation of the squared distance to
the auxiliary vertex. Integration gives a polynomial estimate with a
constant depending only on an upper bound for the side lengths.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

theorem triangle_comparison_on_segment (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ u)
    {x y z : X} {γ : ℝ → X} (h : SmoothSegment g x z γ)
    (huniq : UniqueInterpolation x z)
    {s L : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hl : dist x z ≤ L) (hr : ∀ t ∈ Icc (0:ℝ) 1, dist y (γ t) ≤ L)
    (hend : dist x z - (u z - u x) ≤ s^2)
    (hlin : ∀ t ∈ Icc (0:ℝ) 1, |u (γ t) - (u x + dist x z*t)| ≤ 3*s^2)
    {F : X → ℝ≥0∞} (hF : Measurable F)
    (hE : ∀ w, ENNReal.ofReal (splittingError D u w) ≤ F w)
    (hT : ∀ w, timeCost (fun q => ENNReal.ofReal (splittingError D u q)) y w ≤ F w)
    (hreg : ∀ w, F w ≠ ⊤ → RegularRay g y w)
    (hcost : timeCost F x z < ENNReal.ofReal (s^4)) :
    |dist y z ^ 2 - (dist y x ^ 2 + 2*dist x z*(u x-u y) + dist x z ^ 2)| ≤
      triangleCost L * s := by
  let d := dist x z
  let p := u x - u y
  let r (t : ℝ) := (g.edist y (γ t)).toReal
  let H := quadraticRemainder d p r
  have hr' (t) : r t = dist y (γ t) := (hd _ _).symm
  obtain ⟨hi,hfi,ha⟩ := h.cost_integrable huniq hF hcost
  have hΔ : d - ((u ∘ γ) 1 - (u ∘ γ) 0) ≤ s^2 := by
    simpa only [Function.comp_apply,h.start,h.finish] using! hend
  have h₀ : |H 1 - H 0| ≤ triangleCost L * s := by
    apply triangle_integral_bound hs dist_nonneg hl (h.height_ac hu)
      (h.error_ac hd y p) hi hfi hΔ
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have ht₀ := Ioo_subset_Icc_self ht'
    have hreg' := hreg _ ht
    have hfin := ne_top_of_le_ne_top ht (hT (γ t))
    have hrad := hreg'.taylor_sq D hc hd hu hfin
    have hrad' := hrad.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht (hT (γ t)))
      (by positivity))
    have hE₀ := ENNReal.toReal_mono ht (hE (γ t))
    rw [ENNReal.toReal_ofReal (splittingError_nonneg D u _)] at hE₀
    have hE' : (energy D u (γ t)-1)^2 ≤ (F (γ t)).toReal :=
      (le_add_of_nonneg_right (hessianSq_nonneg D u _)).trans hE₀
    have hdr : HasDerivAt r (deriv r t) t := (h.chain_deriv ht₀ hreg'.2).differentiableAt.hasDerivAt
    change s^3 * |deriv (quadraticRemainder d p r) t| + _ ≤ _
    rw [quadraticRemainder_deriv d p hdr,hr']
    exact triangle_derivative_bound hs hs' dist_nonneg hl dist_nonneg (hr t ht₀)
      ENNReal.toReal_nonneg (h.velocity_error D y hu t ht₀ hreg') hE' hrad'
      (by
        rw [show u (γ t) - u y - (p + d*t) = u (γ t) - (u x + dist x z*t) by
          unfold d p; ring]
        exact hlin t ht₀)
  refine le_trans (le_of_eq ?_) h₀
  unfold H quadraticRemainder
  rw [hr',hr',h.start,h.finish]
  congr 1
  unfold d p
  ring

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Uniform closeness to a 1-Lipschitz function controls the height
everywhere on a segment with nearly extremal endpoint increment. -/
theorem SmoothSegment.height_linear {x z : X} {γ : ℝ → X} (h : SmoothSegment g x z γ)
    {s : ℝ} {u b : X → ℝ} (hb : LipschitzWith 1 b)
    (hend : dist x z - (u z-u x) ≤ s^2)
    (hx : |u x - b x| ≤ s^2) (hz : |u z - b z| ≤ s^2)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, |u (γ t) - b (γ t)| ≤ s^2) :
    ∀ t ∈ Icc (0:ℝ) 1, |u (γ t) - (u x + dist x z*t)| ≤ 3*s^2 := by
  intro t ht
  have h₁ := hb.dist_le_mul x (γ t)
  have h₂ := hb.dist_le_mul (γ t) z
  rw [Real.dist_eq,NNReal.coe_one,one_mul,(h.legs t ht).1] at h₁
  rw [Real.dist_eq,NNReal.coe_one,one_mul,(h.legs t ht).2] at h₂
  rw [abs_le]
  constructor
  · linarith only [hend,(abs_le.mp h₂).1,(abs_le.mp hz).2,(abs_le.mp (hγ t ht)).1]
  · linarith only [(abs_le.mp h₁).1,(abs_le.mp hx).1,(abs_le.mp (hγ t ht)).2,sq_nonneg s]

end CheegerColding
