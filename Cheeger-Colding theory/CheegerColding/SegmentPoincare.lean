import CheegerColding.SegmentInequality
import CheegerColding.SegmentDerivative

/-!
# Local integral oscillation inequalities

We state the two-point Poincaré inequalities so that no division by the
volume of a collapsing ball is needed. The controlling gradient is
integrated over the concentric ball of three times the radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal
namespace CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {k R : ℝ} {o : X}

private theorem oscillation (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (F : X → X → ℝ≥0∞) (E : X → ℝ≥0∞) (hE : Continuous E) (p : ℕ)
    (hF : ∀ x, ∀ᵐ y ∂g.volumeMeasure.restrict (ball x (2*R)),
      F x y ≤ ENNReal.ofReal (dist x y)^p *
        ∫⁻ t in Ioo (0:ℝ) 1, segmentMinimum E x y t ∂volume) :
    (∫⁻ x in ball o R, ∫⁻ y in ball o R, F x y ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal (2*R)^p * (g.volumeMeasure (ball o R) * segmentConstant n k R *
        ∫⁻ z in ball o (3*R), E z ∂g.volumeMeasure) := by
  have htime := segment_time_inequality D hn hc hd hk hR hric measurableSet_ball
    measurableSet_ball (Subset.refl _) (Subset.refl _) hE
  have hhalf (a b : ℝ≥0∞) : (a + a) * b * ENNReal.ofReal (1/2) = a * b := by
    rw [← two_mul, show 2*a*b*ENNReal.ofReal (1/2) = ENNReal.ofReal (1/2)*2*(a*b) by ac_rfl,
      show ENNReal.ofReal (1/2) * 2 = 1 by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num, one_mul]
  rw [hhalf,← mul_assoc] at htime
  refine le_trans ?_ (mul_le_mul_right htime (ENNReal.ofReal (2*R)^p))
  have hfin : ENNReal.ofReal (2*R)^p ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hsub : ball o R ⊆ ball x (2*R) :=
    ball_subset_ball' (by linarith [mem_ball.mp hx,dist_comm x o])
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_mono (Measure.restrict_mono_set _ hsub) (hF x)] with y hy hxy
  refine hxy.trans (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) _) _)
  rw [dist_comm]
  exact (mem_ball.mp (hsub hy)).le

/-- Two-point Poincaré inequality for every natural exponent. -/
theorem poincare_pair_power (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {f : X → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : ℕ) :
    (∫⁻ x in ball o R, ∫⁻ y in ball o R, ENNReal.ofReal |f x - f y|^p
      ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal (2*R)^p * (g.volumeMeasure (ball o R) * segmentConstant n k R *
        ∫⁻ z in ball o (3*R), ENNReal.ofReal (g.tangentNorm z (g.gradient f z))^p ∂g.volumeMeasure) := by
  exact oscillation D hn hc hd hk hR hric
    (fun x y => ENNReal.ofReal |f x - f y|^p)
    (fun z => ENNReal.ofReal (g.tangentNorm z (g.gradient f z))^p)
    ((ENNReal.continuous_pow p).comp (ENNReal.continuous_ofReal.comp (g.continuous_tangentNorm_gradient hf))) p
    (fun x => ae_segment_derivative_pow g hn hc hd f hf x (2*R) (by positivity) p)

/-- Two-point L¹ Poincaré inequality on an intrinsic ball. -/
theorem poincare_pair (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {f : X → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    (∫⁻ x in ball o R, ∫⁻ y in ball o R, ENNReal.ofReal |f x - f y|
      ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal (2*R) * (g.volumeMeasure (ball o R) * segmentConstant n k R *
        ∫⁻ z in ball o (3*R), ENNReal.ofReal (g.tangentNorm z (g.gradient f z)) ∂g.volumeMeasure) := by
  simpa only [pow_one] using poincare_pair_power D hn hc hd hk hR hric hf 1

/-- Two-point L² Poincaré inequality on an intrinsic ball. -/
theorem poincare_pair_sq (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {f : X → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    (∫⁻ x in ball o R, ∫⁻ y in ball o R, ENNReal.ofReal |f x - f y|^2
      ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal (2*R)^2 * (g.volumeMeasure (ball o R) * segmentConstant n k R *
        ∫⁻ z in ball o (3*R), ENNReal.ofReal (g.tangentNorm z (g.gradient f z))^2 ∂g.volumeMeasure) := by
  exact poincare_pair_power D hn hc hd hk hR hric hf 2

end CheegerColding
