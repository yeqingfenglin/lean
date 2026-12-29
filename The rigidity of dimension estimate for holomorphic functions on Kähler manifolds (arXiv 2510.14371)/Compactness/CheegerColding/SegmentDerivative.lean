import CheegerColding.SegmentUnique
import CheegerColding.SegmentMinimum
import PoincareLib.Geometry.Riemannian.Metric.Gradient
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the gradient along minimizing segments

For each initial point almost every endpoint has a unique interpolation at
every internal time. The fundamental theorem of calculus, Cauchy–Schwarz,
and Jensen's inequality bound each positive integral power of the increment
by the corresponding power of distance and the segment integral of the
gradient norm raised to that power.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Poincare.VolumeComparison MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace CheegerColding

/-- A one-dimensional estimate on the unit interval, with the integrable
majorant given in terms of speed and the norm of the gradient. -/
theorem unit_interval_power {F G : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1))
    (hG0 : ∀ t, 0 ≤ G t) (hD : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ F t)
    (hbound : ∀ t ∈ Ioo 0 1, |deriv F t| ≤ d * G t) (m : ℕ) :
    (ENNReal.ofReal |F 0 - F 1|) ^ m ≤
      (ENNReal.ofReal d) ^ m * ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal (G t)) ^ m := by
  have hi : IntegrableOn (fun t => d * G t) (Icc 0 1) :=
    (continuousOn_const.mul hG).integrableOn_Icc
  have hu := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hF
    (fun t ht => (hD t ht).hasDerivAt.hasDerivWithinAt) hi
    (fun t ht => (le_abs_self _).trans (hbound t ht))
  have hl := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le zero_le_one hF
    (fun t ht => (hD t ht).hasDerivAt.hasDerivWithinAt) hi.neg
    (fun t ht => neg_le_of_abs_le (hbound t ht))
  have hinc : |F 0 - F 1| ≤ d * ∫ t in Ioo (0 : ℝ) 1, G t := by
    rw [abs_sub_comm]
    apply abs_le.mpr
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hl
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_const_mul] at hu hl
    exact ⟨hl, hu⟩
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hiG : Integrable G μ := hG.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiGm : Integrable (fun t => G t ^ m) μ :=
    (hG.pow m).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hJ : (∫ t, G t ∂μ) ^ m ≤ ∫ t, G t ^ m ∂μ :=
    (convexOn_pow m).map_integral_le (continuous_id.pow m).continuousOn isClosed_Ici
      (Eventually.of_forall hG0) hiG hiGm
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hinc m
  rw [mul_pow] at hpow
  have hle := hpow.trans (mul_le_mul_of_nonneg_left hJ (pow_nonneg hd m))
  have he := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_pow (abs_nonneg _) m, ENNReal.ofReal_mul (pow_nonneg hd m),
    ENNReal.ofReal_pow hd m, ofReal_integral_eq_lintegral_ofReal hiGm
      (Eventually.of_forall fun t => pow_nonneg (hG0 t) m)] at he
  simpa only [μ, ENNReal.ofReal_pow (hG0 _) m] using he


variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- A smooth constant-speed parametrization of a minimizing segment. -/
structure SmoothSegment (g : RiemannianMetric n X) (x y : X) (γ : ℝ → X) : Prop where
  geodesic : g.IsGeodesicOn γ (Icc 0 1)
  start : γ 0 = x
  finish : γ 1 = y
  speed : ∀ t ∈ Icc (0:ℝ) 1,
    g.tangentNorm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = dist x y
  metric : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (γ s) (γ t) = dist s t * dist x y

omit [ConnectedSpace X] in
theorem SmoothSegment.legs {x y : X} {γ : ℝ → X} (h : SmoothSegment g x y γ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (γ t) = t * dist x y ∧ dist (γ t) y = (1-t) * dist x y := by
  have ha := h.metric 0 ⟨le_rfl,zero_le_one⟩ t ht
  have hb := h.metric t ht 1 ⟨zero_le_one,le_rfl⟩
  rw [h.start,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at ha
  rw [h.finish,dist_comm t,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hb
  exact ⟨ha,hb⟩

theorem smoothSegment_of_complete (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : X) :
    ∃ γ : ℝ → X, SmoothSegment g x y γ := by
  obtain ⟨ε, hε, γ, hγ, h0, h1, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc x y
  have hgeo : g.IsGeodesicOn γ (Icc 0 1) :=
    fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hor : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hder := (hgeo.hasDerivAt_chart_at hor x
    (by simpa only [h0] using mem_extChartAt_source x)).1
  have hspeed := hγ.initial_tangentNorm_eq_of_edist_segment hε h0 hder hmin
  refine ⟨γ, hgeo, h0, h1, fun t ht => ?_, ?_⟩
  · rw [tangentNorm_eq_of_mem_Icc g hgeo ht hor,
      ← tangentNorm_coordDeriv_eq g hgeo hor h0 hder, hd, ← hspeed]
    exact (ENNReal.toReal_ofReal (by exact Real.sqrt_nonneg _)).symm
  · intro s hs t ht
    rw [hd,hmin s hs t ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
      Real.dist_eq,hd]

/-- A minimizing geodesic, with both its speed and its endpoint distances
expressed in terms of the ambient metric. -/
theorem exists_constant_speed_segment (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x y : X) :
    ∃ γ : ℝ → X, g.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.tangentNorm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = dist x y ∧
        dist x (γ t) = t * dist x y ∧ dist (γ t) y = (1 - t) * dist x y := by
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd x y
  exact ⟨γ,hγ.geodesic,hγ.start,hγ.finish,fun t ht => ⟨hγ.speed t ht,hγ.legs t ht⟩⟩

omit [ConnectedSpace X] in
private theorem geodesic_deriv_bound
    {γ : ℝ → X} (hγ : g.IsGeodesicOn γ (Icc 0 1))
    {f : X → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |deriv (f ∘ γ) t| ≤ g.tangentNorm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) *
      g.tangentNorm (γ t) (g.gradient f (γ t)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hD := ((hf.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t
    ((hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero).hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (f ∘ γ)
    (mvfderiv (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t at hD
  rw [hD.deriv, ← g.inner_gradient, mul_comm]
  exact abs_real_inner_le_norm (g.gradient f (γ t)) _


variable [MeasurableSpace X] [BorelSpace X]

/-- Integral powers of the increment are bounded by integrating the
corresponding power of the norm of the gradient on the minimizing fiber. -/
theorem ae_segment_derivative_pow (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (f : X → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : X) (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (Metric.ball x R),
      (ENNReal.ofReal |f x - f y|) ^ m ≤ (ENNReal.ofReal (dist x y)) ^ m *
        ∫⁻ t in Ioo (0 : ℝ) 1, segmentMinimum
          (fun z => (ENNReal.ofReal (g.tangentNorm z (g.gradient f z))) ^ m) x y t ∂volume := by
  filter_upwards [ae_unique_segment g hn hc hd x R hR] with y huniq
  obtain ⟨γ, hγ, h0, h1, hspeed⟩ := exists_constant_speed_segment hc hd x y
  let G := fun t => g.tangentNorm (γ t) (g.gradient f (γ t))
  have hcont : ContinuousOn γ (Icc 0 1) := hγ.contMDiffOn.continuousOn
  have hdiff (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (f ∘ γ) t :=
    ((hf.mdifferentiable (by simp) _).comp t
      ((hγ.contMDiffAt (Ioo_subset_Icc_self ht)).mdifferentiableAt one_ne_zero)).differentiableAt
  have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |deriv (f ∘ γ) t| ≤ dist x y * G t := by
    have h := geodesic_deriv_bound hγ hf (Ioo_subset_Icc_self ht)
    rwa [(hspeed t (Ioo_subset_Icc_self ht)).1] at h
  have hi := unit_interval_power (F := f ∘ γ) (G := G) dist_nonneg
    (hf.continuous.comp_continuousOn hcont)
    ((g.continuous_tangentNorm_gradient hf).comp_continuousOn hcont)
    (fun _ => Real.sqrt_nonneg _) hdiff hb m
  rw [Function.comp_apply, Function.comp_apply, h0, h1] at hi
  refine hi.trans_eq (congrArg (fun u => (ENNReal.ofReal (dist x y)) ^ m * u) ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨_, hl, hr⟩ := hspeed t (Ioo_subset_Icc_self ht)
  exact (segmentMinimum_eq (fun z => (ENNReal.ofReal (g.tangentNorm z (g.gradient f z))) ^ m)
    hl hr (huniq t ht.1 ht.2)).symm

/-- The integrable gradient bound for smooth functions. -/
theorem ae_segment_derivative (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (f : X → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : X) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (Metric.ball x R),
      ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal (dist x y) *
        ∫⁻ t in Ioo (0 : ℝ) 1, segmentMinimum
          (fun z => ENNReal.ofReal (g.tangentNorm z (g.gradient f z))) x y t ∂volume := by
  simpa only [pow_one] using ae_segment_derivative_pow g hn hc hd f hf x R hR 1

/-- The quadratic segment estimate for the Dirichlet energy. -/
theorem ae_segment_derivative_sq (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (f : X → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : X) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (Metric.ball x R),
      (ENNReal.ofReal |f x - f y|) ^ 2 ≤ (ENNReal.ofReal (dist x y)) ^ 2 *
        ∫⁻ t in Ioo (0 : ℝ) 1, segmentMinimum
          (fun z => (ENNReal.ofReal (g.tangentNorm z (g.gradient f z))) ^ 2) x y t ∂volume :=
  ae_segment_derivative_pow g hn hc hd f hf x R hR 2

end CheegerColding
