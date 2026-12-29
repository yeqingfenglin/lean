import CheegerColding.SegmentTransport
import CheegerColding.SegmentFubini
import CheegerColding.SegmentUnique
import PoincareLib.Geometry.Riemannian.Measure.LocalFinite

/-!
# The segment inequality with a local lower Ricci bound

The two endpoint sets need not coincide. The segment integral agrees
with arclength integration along any constant-speed minimizing segment
for almost every second endpoint. No lower volume bound is imposed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal
namespace CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X]

/-- The factor outside the integral converts time into arclength. -/
def segmentIntegral (f : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (dist x y) * ∫⁻ t in Ioo (0:ℝ) 1, segmentMinimum f x y t ∂volume

variable [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- Simultaneous in the segment and the integrand. -/
theorem ae_segmentIntegral_eq (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (x : X) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (ball x R), ∀ σ : ℝ → X,
      σ 0 = x → σ 1 = y →
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (σ s) (σ t) = dist s t * dist x y) →
      ∀ f : X → ℝ≥0∞, segmentIntegral f x y =
        ENNReal.ofReal (dist x y) * ∫⁻ t in Ioo (0:ℝ) 1, f (σ t) ∂volume := by
  filter_upwards [ae_unique_segment g hn hc hd x R hR] with y hy σ h₀ h₁ hσ f
  unfold segmentIntegral
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hL := hσ 0 ⟨le_rfl,zero_le_one⟩ t ⟨ht.1.le,ht.2.le⟩
  have hU := hσ t ⟨ht.1.le,ht.2.le⟩ 1 ⟨zero_le_one,le_rfl⟩
  rw [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1.le] at hL
  rw [h₁,dist_comm t,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hU
  exact segmentMinimum_eq f hL hU (hy t ht.1 ht.2)

variable {k R : ℝ} {o : X} {A B : Set X}

/-- Parameter-time estimate with half the sum of the endpoint measures. -/
theorem segment_time_inequality_lsc (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ ball o R) (hb : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0:ℝ) 1, segmentMinimum f x y t ∂volume
      ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      (g.volumeMeasure A + g.volumeMeasure B) *
        (segmentConstant n k R * ∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure) *
          ENNReal.ofReal (1/2) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  exact segment_fubini_sharp_lsc hf hA hB
    (fun x hx _ ht => segment_half_lsc D hn hc hd hk hR hric hB hb hf (ha hx) ht)
    (fun y hy _ ht => segment_half_lsc D hn hc hd hk hR hric hA ha hf (hb hy) ht)

theorem segment_time_inequality (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ ball o R) (hb : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : Continuous f) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioo (0:ℝ) 1, segmentMinimum f x y t ∂volume
      ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      (g.volumeMeasure A + g.volumeMeasure B) *
        (segmentConstant n k R * ∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure) *
          ENNReal.ofReal (1/2) :=
  segment_time_inequality_lsc D hn hc hd hk hR hric hA hB ha hb hf.lowerSemicontinuous

/-- Cheeger–Colding segment inequality for continuous nonnegative data.
At k = 0 the dimension constant in this bound reduces to 2^n. -/
theorem segment_inequality (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k) (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : A ⊆ ball o R) (hb : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : Continuous f) :
    (∫⁻ x in A, ∫⁻ y in B, segmentIntegral f x y ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal R * (g.volumeMeasure A + g.volumeMeasure B) *
        segmentConstant n k R * ∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure := by
  have htime := segment_time_inequality D hn hc hd hk hR hric hA hB ha hb hf
  have h := mul_le_mul_right htime (ENNReal.ofReal (2*R))
  rw [mul_comm _ (ENNReal.ofReal (1/2)), ← mul_assoc (ENNReal.ofReal (2*R)),
    ← ENNReal.ofReal_mul (by positivity), show 2*R*(1/2) = R by ring] at h
  simp only [mul_assoc] at h ⊢
  refine le_trans ?_ h
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hB] with y hy
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  linarith only [dist_triangle x o y, dist_comm o y, mem_ball.mp (ha hx),mem_ball.mp (hb hy)]

end CheegerColding
